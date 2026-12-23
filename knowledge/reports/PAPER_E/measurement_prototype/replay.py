"""Rebuild the study from the named source files. No output is written to the source tree."""
from pathlib import Path
import argparse
from hashlib import sha256
import os
import re
import subprocess as sp
import tempfile
from graphlib import TopologicalSorter

here = Path(__file__).resolve().parent
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--root", type=Path, default=here.parents[3], help="CNNA checkout root")
cli.add_argument("--reuse-studies", action="store_true", help="use prebuilt study dependencies on LEAN_PATH")
cli.add_argument("--extension-only", action="store_true", help="rebuild only the 58 Review 16 modules with previous dependencies on LEAN_PATH")
cli.add_argument("--logs", type=Path, help="empty or new output directory")
args = cli.parse_args()
root = args.root.resolve()
if args.logs:
    args.logs.mkdir(parents=True, exist_ok=True)
    if any(args.logs.iterdir()):
        raise SystemExit("use an empty directory for logs")

def report(log, text):
    if args.logs:
        (args.logs / log).write_text(text)
    print(text, end="", flush=True)

def run(cmd, **kwargs):
    r = sp.run(cmd, text=True, stdout=sp.PIPE, stderr=sp.STDOUT, **kwargs)
    if r.returncode:
        raise SystemExit(f"{cmd} exited {r.returncode}\n{r.stdout}")
    return r.stdout

version = run(["lean","--version"])
if "version 4.35.0," not in version:
    raise SystemExit(version)
report("toolchain.log", version)

def checked(group):
    result = {}
    for line in (here / "evidence" / (group + ".tsv")).read_text().splitlines():
        name, digest, path = line.split("\t")
        p = root / path
        if name in result or sha256(p.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Duplicate module or source mismatch for {p}")
        result[name] = p
    return result

products, parents = checked("products"), checked("studies")
modules = {p.stem:p for folder in ("formal","coding","carry","angle","lorentz","static","space","front","train","serial","dot","window","readthrough","trigger","execproof","tracking","adapter","fixed","regrowth","recurrence","sweep","algorithm","completion","breach","service","ensemble","ancillary","dot8support","dot8","many8","pad8","fast9","lag11","cert11","clock11","source12","link13","live14","unit15","unit16")
           for p in sorted((here / folder).glob("*.lean"))}
if set(modules).intersection(parents) or not {"Unit16Installation","Unit16Removed","Unit16Trial","Unit16ARecord","Unit16LActual","Unit16LPrepare","Unit15Fuel","Unit15Sharp","Unit15Errors","Unit15TRotateStrict","Unit15SPassive","Unit15DSigned","Unit15TPatch","Unit15TAxis","Live14Direct","Flow14Rest","Det14Record","Live14Total","Pulse14Sharp","Link13Record","Action13Units","Time13Frame","Rot13Synthesis","Pilot12Experiment","Sync12Digital","Herald12Stored","Rot12Lock","Long11Faults","Long11Test","Cert11Values","Clock11Gate","FastRun","FastRows","FastOptimal","FastAdmission","PadVariableRun","PadRowwise","PadRun","PadBlocks","DotDelayedChoice","PortController","ChannelWindows","DotServiceWindow","BreachPair","BreachLive","ServiceEffect","ServiceProgram","GridComparison","PreloadedRay","DimResponse","RobustGap","H11Uniform","H12Remainder","H12Auxiliary","WeakGain","OffsetWitness","RegrowthCollision","DotTrainGain","TrackingBench","GainBridge","ArmRate","PhaseCaptureAdapter","LagLimits","LagFrame","CosSeparation","ScreenMeter","StaticPreload","OpticalMeter","UniformSign","Ranging","FrontAttenuation","TrainLag","SerialLocal","SerialExtension","Retention","BenchProtocol","NoExactTrace","WindowWitness","ThresholdControl","BinaryGates","CoupledRange","CoupledInlet"} <= modules.keys():
    raise SystemExit("Unexpected study layout")
if parents["JointStep"].read_bytes() != products["Phase3_0261.CL288JointStep"].read_bytes():
    raise SystemExit("Resolve JointStep collision explicitly before continuing.")
print("sources",len(products),"project,",len(parents),"upstream studies,",len(modules),"new")
needed = set(modules)
graph = {}
for k,p in {**parents,**modules}.items():
    deps = re.findall(r"^(?:(?:public|private) )?import\s+([\w.]+)",p.read_text(),re.M)
    for dep in deps:
        if dep not in products and dep not in modules and dep not in parents and dep not in {"Init","Lean","Std"}:
            raise SystemExit("Unknown dependency: "+dep)
    graph[k] = [d for d in deps if d in parents or d in modules]
order = list(TopologicalSorter(graph).static_order())
order = [m for m in order if m in needed or not args.reuse_studies]

if args.extension_only:
    needed = {m for m,p in modules.items() if p.parent.name in {"unit16"}}
    if len(needed) != 58:
        raise SystemExit("Unexpected Review 16 module count")
    order = [m for m in order if m in needed]

def probe(names):
    return "import Lean\n" + "".join("import "+m+"\n" for m in names) + """
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let selected : Array Name := #[""" + ",".join("`"+m for m in names) + """]
  let e ← getEnv
  let mut found : Std.HashSet Name := {}
  let mut total := 0
  let mut proofs := 0
  let mut ax : Std.HashMap Name Nat := {}
  for (n, ci) in e.constants.map₁.toList do
    if let some idx := e.getModuleIdxFor? n then
      let md := e.header.moduleNames[idx.toNat]!
      if selected.contains md then
        found := found.insert md
        total := total + 1
        if ci matches .thmInfo _ then proofs := proofs + 1
        for a in ← Lean.collectAxioms n do
          unless a == `propext || a == `Quot.sound do
            throwError "disallowed axiom {a} at {n}"
          ax := ax.insert a (ax.getD a 0 + 1)
  for m in selected do
    unless found.contains m do throwError "empty or absent module {m}"
  IO.println s!"modules={found.size} declarations={total} theorem_constants={proofs}"
  for (a,c) in ax.toList do IO.println s!"{a}: {c}"
#print axioms CNNA.PaperEBreach.native_pair_witness
#print axioms CNNA.PaperEService.deficit_iff
#print axioms CNNA.PaperEService.transaction
#print axioms CNNA.PaperEService.progress
#print axioms CNNA.PaperEService.captured_total
#print axioms CNNA.PaperEService.local_exact
#print axioms CNNA.PaperEService.pair_exact
#print axioms CNNA.PaperEService.next_poll
#print axioms CNNA.PaperEService.contrast
#print axioms CNNA.PaperEService.dark_bound
#print axioms CNNA.PaperEService.reached_contrast
#print axioms CNNA.PaperEBreach.captured_live
#print axioms CNNA.PaperEBreach.captured_settings
#print axioms CNNA.PaperEGrid.comparison
#print axioms CNNA.PaperEAncillary.drp_test
#print axioms CNNA.PaperEAncillary.no_ray_homogeneity
#print axioms CNNA.DotHiddenEffectMixture.actual_hidden_effect_cap
#print axioms CNNA.DotWindowCounting.actual_empty_window
#print axioms CNNA.DotRenewBackAction.actual_partial_cross
#print axioms CNNA.PaperEEmpty.small_return
#print axioms CNNA.PaperESweep.sweep_budget
#print axioms CNNA.PaperESweep.cover_all
#print axioms CNNA.PaperEEmpty.finite_empty
#print axioms CNNA.PaperEAlgorithm.computed
#print axioms CNNA.PaperEAlgorithm.both_settings
#print axioms CNNA.PaperETracking.test_level
#print axioms CNNA.PaperETracking.dim_response
#print axioms CNNA.PaperEEmpty.robust_gap
#print axioms CNNA.PaperEEmpty.gap_settings
#print axioms CNNA.PaperECompletion.both
#print axioms CNNA.PaperECompletion.sustained
#print axioms CNNA.PaperECompletion.no_common_auxiliary
#print axioms CNNA.PaperEActivation.bench_tracking
#print axioms CNNA.DotActiveDetector.captured_backlog
#print axioms CNNA.DotActiveDetector.no_full_either_setting
#print axioms CNNA.DotPhaseCaptureAdapter.phaseCapture_receipt_budget
#print axioms CNNA.PaperETracking.captured_tracking
#print axioms CNNA.PaperETracking.ideal_settings
#print axioms CNNA.PaperETracking.refined_gap
#print axioms CNNA.PaperETracking.retarded_output
#print axioms CNNA.PaperETracking.arm_rate
#print axioms CNNA.PaperETracking.weak_settings
#print axioms CNNA.PaperEBarrier.captured_barrier
#print axioms CNNA.PaperEBarrier.verified_preload
#print axioms CNNA.PaperEBarrier.captured_shift
#print axioms CNNA.PaperERegeneration.bench_finished
#print axioms CNNA.PaperERegeneration.native_balance
#print axioms CNNA.PaperERegeneration.same_pattern
#print axioms CNNA.PaperERegeneration.never_finishes
#print axioms CNNA.PaperERegeneration.delayed
#print axioms CNNA.PaperERegeneration.Control.double_completion
#print axioms CNNA.PaperEActivation.closed_budget
#print axioms CNNA.PaperEActivation.finite_prototype
#print axioms CNNA.PaperEActivation.certified_settings
#print axioms CNNA.PaperEActivation.exclusive
#print axioms CNNA.PaperEActivation.silent
#print axioms CNNA.PaperEActivation.executable
#print axioms CNNA.PaperEActivation.retained
#print axioms CNNA.PaperEActivation.cross_defect
#print axioms CNNA.PaperEActivation.neither_setting
#print axioms CNNA.PaperEActivation.equal_control
#print axioms CNNA.PaperEWindow.Binary.witness
#print axioms CNNA.PaperEWindow.Binary.double_release
#print axioms CNNA.PaperEWindow.Binary.lamp_witness
#print axioms CNNA.PaperEWindow.running_cubic
#print axioms CNNA.PaperEWindow.drive_balance
#print axioms CNNA.PaperEWindow.balanced_control
#print axioms CNNA.PaperECapture.blind_left
#print axioms CNNA.PaperECapture.slot_location
#print axioms CNNA.PaperECapture.current_bank
#print axioms CNNA.PaperECapture.exhausted
#print axioms CNNA.PaperECapture.no_return
#print axioms CNNA.PaperEExact.certified_iff
#print axioms CNNA.PaperEExact.accept_bit
#print axioms CNNA.PaperEExact.launch_window
#print axioms CNNA.PaperELag.theorem_eight
#print axioms CNNA.PaperELag.finite_realization
#print axioms CNNA.PaperELag.aperiodic
#print axioms CNNA.PaperELag.recorded_in_every_frame
#print axioms CNNA.PaperELag.frame_cubic
#print axioms CNNA.PaperELag.independent_separation
#print axioms CNNA.PaperEAngle.unique
#print axioms CNNA.PaperETrain.total
#print axioms CNNA.PaperETrain.first_contact
#print axioms CNNA.PaperETrain.block_index
#print axioms CNNA.PaperETrain.limit_at_stations
#print axioms CNNA.PaperETrain.finite_at_stations
#print axioms CNNA.PaperEFront.distance_exists
#print axioms CNNA.PaperEFront.both_below
#print axioms CNNA.PaperEFront.trapped_exists
#print axioms CNNA.PaperESpace.reference_run
#print axioms CNNA.PaperESpace.uniform_iff
#print axioms CNNA.PaperESpace.calibrated_test
#print axioms CNNA.PaperESpace.decoded
#print axioms CNNA.PaperESpace.stationary
#print axioms CNNA.PaperESpace.flight
#print axioms CNNA.PaperESpace.shorter
#print axioms CNNA.PaperESpace.same_dynamics
#print axioms CNNA.PaperESpace.feasible
#print axioms CNNA.PaperESpace.site_line
#print axioms CNNA.PaperESpace.uncorrected
#print axioms CNNA.PaperESerial.local_word
#print axioms CNNA.PaperESerial.recorded
#print axioms CNNA.PaperEPadding.immediate_iff
#print axioms CNNA.PaperEPadding.fast_optimal
#print axioms CNNA.PaperEPadding.hot_test_iff
#print axioms CNNA.PaperEPadding.fast_transaction
#print axioms CNNA.PaperEPadding.fast_rows
#print axioms CNNA.PaperEPadding.fast_one_run
#print axioms CNNA.PaperEPadding.rowwise
#print axioms CNNA.PaperEPadding.variable_one_run
#print axioms CNNA.PaperEPadding.one_run
#print axioms CNNA.PaperEPadding.finite_blocks
#print axioms CNNA.PaperEPadding.actual
#print axioms CNNA.DotServiceBudget.pair_capacity_obstruction
#print axioms CNNA.DotServiceWindow.window_balance
#print axioms CNNA.PaperEPortController.impossible_omega
#print axioms CNNA.DotDelayedChoice.closed_formula
#print axioms CNNA.DotDelayedChoice.one_path_no_fringe
#print axioms CNNA.PaperEChannels.rotating_exclusive
#print axioms CNNA.PaperEChannels.balanced_failure
#print axioms CNNA.PaperEChannels.error_count
#print axioms CNNA.PaperELag.Long.nearMean
#print axioms CNNA.PaperELag.Long.exact_limits
#print axioms CNNA.PaperELag.Long.marginals
#print axioms CNNA.PaperELag.Long.sparse_limits
#print axioms CNNA.PaperELag.Long.transformed
#print axioms CNNA.PaperELag.Long.value100
#print axioms CNNA.PaperELag.Long.value752
#print axioms CNNA.PaperELag.Long.common_run
#print axioms CNNA.PaperELag.Long.empirical_limits
#print axioms CNNA.PaperELag.Long.sparse_ratio
#print axioms CNNA.PaperELag.Long.cubic_both
#print axioms CNNA.PaperELag.Long.instance_exists
#print axioms CNNA.PaperELag.Long.two_runs
#print axioms CNNA.PaperELag.Long.paced_checkpoints
#print axioms CNNA.PaperELag.Long.signs_at_first
#print axioms CNNA.PaperEClock.two_clocks
#print axioms CNNA.PaperEClock.duration
#print axioms CNNA.PaperEClock.pilot_delay
#print axioms CNNA.PaperEClock.fixed_span
#print axioms CNNA.PaperEClock.synchronized
#print axioms CNNA.PaperEClock.pair_iff
#print axioms CNNA.PaperEClock.pace_rows
#print axioms CNNA.PaperEClock.jitter_pair
#print axioms CNNA.PaperEClock.calibrated
#print axioms CNNA.PaperEClock.rest_duration
#print axioms CNNA.PaperEClock.any_pace
#print axioms CNNA.PaperESource.exists_machine
#print axioms CNNA.PaperESource.step_pair
#print axioms CNNA.PaperESource.step_inverse
#print axioms CNNA.PaperESource.step_add
#print axioms CNNA.PaperESource.step_scale
#print axioms CNNA.PaperESource.steady_iff
#print axioms CNNA.PaperESource.steady_source
#print axioms CNNA.PaperESource.emitted
#print axioms CNNA.PaperESource.ledger
#print axioms CNNA.PaperESource.output_error
#print axioms CNNA.PaperESource.from_dark
#print axioms CNNA.PaperESource.missing
#print axioms CNNA.PaperETrigger.born_source
#print axioms CNNA.PaperETrigger.exhaustion
#print axioms CNNA.PaperETrigger.no_joint_isometry
#print axioms CNNA.PaperETrigger.common_state
#print axioms CNNA.PaperETrigger.cell_truth
#print axioms CNNA.PaperETrigger.one_gain
#print axioms CNNA.PaperETrigger.lamp_time
#print axioms CNNA.PaperETrigger.lamp_counts
#print axioms CNNA.PaperETrigger.Live.cost
#print axioms CNNA.PaperETrigger.Live.resolved
#print axioms CNNA.PaperETrigger.Live.tracks
#print axioms CNNA.PaperETrigger.Live.complete
#print axioms CNNA.PaperETrigger.Live.to_receivers
#print axioms CNNA.PaperEHerald.trace
#print axioms CNNA.PaperEHerald.indexed
#print axioms CNNA.PaperEHerald.time_from_tags
#print axioms CNNA.PaperEHerald.digit_iff
#print axioms CNNA.PaperESync.weight_clock
#print axioms CNNA.PaperESync.free_mismatch
#print axioms CNNA.PaperESync.from_detector
#print axioms CNNA.PaperEPilot.law
#print axioms CNNA.PaperEPilot.gain_iff
#print axioms CNNA.PaperEPilot.indexed
#print axioms CNNA.PaperEPilot.conserved
#print axioms CNNA.PaperEPilot.bounded
#print axioms CNNA.PaperEPilot.spacing
#print axioms CNNA.PaperEPilot.build
#print axioms CNNA.PaperEPilot.sharp
#print axioms CNNA.PaperEPilot.missed_after
#print axioms CNNA.PaperEPilot.missed_record
#print axioms CNNA.PaperEPilot.pairing_loss
#print axioms CNNA.PaperEPilot.event_iff
#print axioms CNNA.PaperEPilot.intervals
#print axioms CNNA.PaperEPilot.duration
#print axioms CNNA.PaperEPilot.experiment
#print axioms CNNA.PaperEAction.intertwines
#print axioms CNNA.PaperEAction.transfer
#print axioms CNNA.PaperEAction.oscillator
#print axioms CNNA.PaperEAction.h_exact
#print axioms CNNA.PaperEAction.comm_eq
#print axioms CNNA.PaperEAction.swept
#print axioms CNNA.PaperEAction.live_oscillator
#print axioms CNNA.PaperEAction.live_response
#print axioms CNNA.PaperEAction.lamp_law
#print axioms CNNA.PaperEAction.accumulated
#print axioms CNNA.PaperEAction.packet
#print axioms CNNA.PaperEAction.stamped
#print axioms CNNA.PaperEAction.interarrival_obstruction
#print axioms CNNA.PaperEAction.below
#print axioms CNNA.PaperEAction.calibrated
#print axioms CNNA.PaperEAction.dilation
#print axioms CNNA.PaperERotor.J_plane
#print axioms CNNA.PaperERotor.native_winding
#print axioms CNNA.PaperERotor.identical_tests
#print axioms CNNA.PaperERotor.distinct_sense
#print axioms CNNA.PaperERotor.spin_action
#print axioms CNNA.PaperERotor.unique_lift
#print axioms CNNA.PaperERotor.recorded_lift
#print axioms CNNA.PaperERotor.embedded_action
#print axioms CNNA.PaperERotor.stored_norm
#print axioms CNNA.PaperERotor.decode
#print axioms CNNA.PaperERotor.future
#print axioms CNNA.PaperERotor.covariant_sense
#print axioms CNNA.PaperERotor.native_decode
#print axioms CNNA.PaperERotor.transverse_generator
#print axioms CNNA.PaperERotor.source_lift
#print axioms CNNA.PaperERadar.isometry
#print axioms CNNA.PaperERadar.echo_iff
#print axioms CNNA.PaperERadar.stored_input
#print axioms CNNA.PaperERadar.receiver
#print axioms CNNA.PaperERadar.history
#print axioms CNNA.PaperERadar.first_stored_iff
#print axioms CNNA.PaperERadar.no_spurious
#print axioms CNNA.PaperERadar.decode
#print axioms CNNA.PaperERadar.measured
#print axioms CNNA.PaperERadar.radar
#print axioms CNNA.PaperERadar.from_record
#print axioms CNNA.PaperELink.date_iff
#print axioms CNNA.PaperELink.shortest
#print axioms CNNA.PaperELink.no_unit
#print axioms CNNA.PaperELink.span_plan
#print axioms CNNA.PaperELink.raw_next
#print axioms CNNA.PaperELink.exact_pace
#print axioms CNNA.PaperELink.states
#print axioms CNNA.PaperELink.gate
#print axioms CNNA.PaperELink.light_test
#print axioms CNNA.PaperELink.null_times
#print axioms CNNA.PaperELink.edges
#print axioms CNNA.PaperELink.on_edge
#print axioms CNNA.PaperELink.dated
#print axioms CNNA.PaperELink.joint_experiment
#print axioms CNNA.PaperELink.echo_calibration
#print axioms CNNA.PaperELink.compatibility
#print axioms CNNA.PaperELink.survives
#print axioms CNNA.PaperELink.origin_time
#print axioms CNNA.PaperELink.trace_to_source
#print axioms CNNA.PaperELive.withdrawal_balance
#print axioms CNNA.PaperELive.agreement
#print axioms CNNA.PaperELive.debit_balance
#print axioms CNNA.PaperELive.full_source_total
#print axioms CNNA.PaperELive.no_copy
#print axioms CNNA.PaperELive.actual_defect
#print axioms CNNA.PaperELive.debit_iff_gain
#print axioms CNNA.PaperELive.finite_only
#print axioms CNNA.PaperELive.flown
#print axioms CNNA.PaperELive.caughtPair
#print axioms CNNA.PaperELive.weight_exact
#print axioms CNNA.PaperELive.weight_bounds
#print axioms CNNA.PaperELive.fractional_cost
#print axioms CNNA.PaperELive.buffer_exhausted
#print axioms CNNA.PaperELive.final_charge
#print axioms CNNA.PaperELive.signed_history
#print axioms CNNA.PaperELive.tracks
#print axioms CNNA.PaperELive.fast_gain
#print axioms CNNA.PaperELive.live_schedule
#print axioms CNNA.PaperELive.live_exclusive
#print axioms CNNA.PaperELive.corrected
#print axioms CNNA.PaperELive.live_pair_iff
#print axioms CNNA.PaperELive.live_counts
#print axioms CNNA.PaperELive.actual_signed
#print axioms CNNA.PaperELive.record_origin
#print axioms CNNA.PaperELive.no_overlap
#print axioms CNNA.PaperELive.waveform
#print axioms CNNA.PaperELive.funded
#print axioms CNNA.PaperELive.transmit
#print axioms CNNA.PaperELive.split_cost
#print axioms CNNA.PaperELive.lockstep
#print axioms CNNA.PaperELive.same_run
#print axioms CNNA.PaperELive.no_packets
#print axioms CNNA.PaperELive.pilot_read
#print axioms CNNA.PaperELive.total
#print axioms CNNA.PaperELive.sharp_debit
#print axioms CNNA.PaperELive.first_rank
#print axioms CNNA.PaperELive.from_loop
#print axioms CNNA.PaperELive.gap_law
#print axioms CNNA.PaperELive.robust_live
#print axioms CNNA.PaperELive.certify
#print axioms CNNA.PaperELive.autonomous
#print axioms CNNA.PaperELive.no_divider
#print axioms CNNA.PaperELive.direct_clock
#print axioms CNNA.PaperEUnit.prepared
#print axioms CNNA.PaperEUnit.fuel_state
#print axioms CNNA.PaperEUnit.actual_debit
#print axioms CNNA.PaperEUnit.port_energy
#print axioms CNNA.PaperEUnit.ready_release
#print axioms CNNA.PaperEUnit.actual_contact
#print axioms CNNA.PaperEUnit.wire_pair
#print axioms CNNA.PaperEUnit.wire_inverse
#print axioms CNNA.PaperEUnit.unitary
#print axioms CNNA.PaperEUnit.actual_yield
#print axioms CNNA.PaperEUnit.product_law
#print axioms CNNA.PaperEUnit.port_contact
#print axioms CNNA.PaperEUnit.opposite_signs
#print axioms CNNA.PaperEUnit.turn_norm
#print axioms CNNA.PaperEUnit.same_port
#print axioms CNNA.PaperEUnit.exchange
#print axioms CNNA.PaperEUnit.bias
#print axioms CNNA.PaperEUnit.cubic
#print axioms CNNA.PaperEUnit.partial_unfinished
#print axioms CNNA.PaperEUnit.optimal
#print axioms CNNA.PaperEUnit.more
#print axioms CNNA.PaperEUnit.two_necessary
#print axioms CNNA.PaperEUnit.no_finite_bank
#print axioms CNNA.PaperEUnit.full_cost
#print axioms CNNA.PaperEUnit.error_floor
#print axioms CNNA.PaperEUnit.Detector.sharp
#print axioms CNNA.PaperEUnit.Detector.signed_identity
#print axioms CNNA.PaperEUnit.Detector.signed_bound
#print axioms CNNA.PaperEUnit.Detector.signed_no_contact
#print axioms CNNA.PaperEUnit.Detector.signed_after
#print axioms CNNA.PaperEUnit.Detector.signed_immediate
#print axioms CNNA.PaperEUnit.Detector.before_scan
#print axioms CNNA.PaperEUnit.Detector.after_scan
#print axioms CNNA.PaperEUnit.Transport.actual
#print axioms CNNA.PaperEUnit.Transport.orbit
#print axioms CNNA.PaperEUnit.Transport.complex_unitary
#print axioms CNNA.PaperEUnit.Transport.no_equal_orientation
#print axioms CNNA.PaperEUnit.Transport.pre_scan
#print axioms CNNA.PaperEUnit.Transport.pre_supply
#print axioms CNNA.PaperEUnit.Transport.Orbit.scan_iso
#print axioms CNNA.PaperEUnit.Transport.Orbit.ready_meter
#print axioms CNNA.PaperEUnit.Transport.Orbit.never_full
#print axioms CNNA.PaperEUnit.Source.actual
#print axioms CNNA.PaperEUnit.Source.minimum
#print axioms CNNA.PaperEUnit.Source.combined_minimum
#print axioms CNNA.PaperEUnit.Source.targets
#print axioms CNNA.PaperEUnit.Source.rail_bound
#print axioms CNNA.PaperEUnit.Source.leakage
#print axioms CNNA.PaperEUnit.Source.no_independent_rail
#print axioms CNNA.PaperEUnit.Arrival.after_delay
#print axioms CNNA.PaperEUnit.Arrival.silent
#print axioms CNNA.PaperEUnit.Arrival.unfilled
#print axioms CNNA.PaperEUnit.Arrival.sent_pair
#print axioms CNNA.PaperEUnit.Arrival.initial_silence
#print axioms CNNA.PaperEUnit.Arrival.faithful
#print axioms CNNA.PaperEUnit.Arrival.withdraw_zero
#print axioms CNNA.PaperEUnit.Arrival.load_eq
#print axioms CNNA.PaperEUnit.Arrival.arrive
#print axioms CNNA.PaperEUnit.Arrival.consumed
#print axioms CNNA.PaperEUnit.Arrival.operated
#print axioms CNNA.PaperEUnit.Arrival.factored
#print axioms CNNA.PaperEUnit.Arrival.signed_row
#print axioms CNNA.PaperEUnit.Arrival.recorded
#print axioms CNNA.PaperEUnit.Arrival.saved
#print axioms CNNA.PaperEUnit.Arrival.stream_eq
#print axioms CNNA.PaperEUnit.Arrival.wire_account
#print axioms CNNA.PaperEUnit.Arrival.all_rows
#print axioms CNNA.PaperEUnit.Arrival.drained_at_end
#print axioms CNNA.PaperEUnit.Arrival.closed
#print axioms CNNA.PaperEUnit.Arrival.extended
#print axioms CNNA.PaperEUnit.Arrival.composed
#print axioms CNNA.PaperEUnit.Arrival.chained
#print axioms CNNA.PaperEUnit.Arrival.herm_parts
#print axioms CNNA.PaperEUnit.Arrival.twice
#print axioms CNNA.PaperEUnit.Arrival.unitary
#print axioms CNNA.PaperEUnit.Arrival.exchange
#print axioms CNNA.PaperEUnit.Arrival.empty
#print axioms CNNA.PaperEUnit.Arrival.untouched
#print axioms CNNA.PaperEUnit.Arrival.removed
#print axioms CNNA.PaperEUnit.Arrival.cost
#print axioms CNNA.PaperEUnit.Arrival.feedback_eq
#print axioms CNNA.PaperEUnit.Arrival.returned
#print axioms CNNA.PaperEUnit.Arrival.tracked
#print axioms CNNA.PaperEUnit.Arrival.no_distortion
#print axioms CNNA.PaperEUnit.Arrival.pick_index
#print axioms CNNA.PaperEUnit.Arrival.forwarded
#print axioms CNNA.PaperEUnit.Arrival.forwarded_live
#print axioms CNNA.PaperEUnit.Arrival.change_test
#print axioms CNNA.PaperEUnit.Arrival.test_gate
#print axioms CNNA.PaperEUnit.Arrival.adjoint
#print axioms CNNA.PaperEUnit.Arrival.isometry
#print axioms CNNA.PaperEUnit.Arrival.inverse
#print axioms CNNA.PaperEUnit.Arrival.additive
#print axioms CNNA.PaperEUnit.Arrival.homogeneous
#print axioms CNNA.PaperEUnit.Arrival.older
#print axioms CNNA.PaperEUnit.Arrival.propagated
#print axioms CNNA.PaperEUnit.Arrival.after_load
#print axioms CNNA.PaperEUnit.Arrival.clear
#print axioms CNNA.PaperEUnit.Arrival.port_unobstructed
#print axioms CNNA.PaperEUnit.Arrival.next_archive
#print axioms CNNA.PaperEUnit.Arrival.debit
#print axioms CNNA.PaperEUnit.Arrival.ledger
#print axioms CNNA.PaperEUnit.Arrival.live_wire
#print axioms CNNA.PaperEUnit.Arrival.live_operated
#print axioms CNNA.PaperEUnit.Arrival.online_step
#print axioms CNNA.PaperEUnit.Arrival.online_eq
#print axioms CNNA.PaperEUnit.Arrival.online_map
#print axioms CNNA.PaperEUnit.Arrival.online_recorded
#print axioms CNNA.PaperEUnit.Arrival.online_signed
#print axioms CNNA.PaperEUnit.Arrival.diagonal
#print axioms CNNA.PaperEUnit.Arrival.store_gram
#print axioms CNNA.PaperEUnit.Arrival.online_form
#print axioms CNNA.PaperEUnit.Arrival.online_usage
#print axioms CNNA.PaperEUnit.Arrival.online_pair
#print axioms CNNA.PaperEUnit.Arrival.online_all_rows
#print axioms CNNA.PaperEUnit.Arrival.online_closed
#print axioms CNNA.PaperEUnit.Arrival.read_write
#print axioms CNNA.PaperEUnit.Arrival.write_test
#print axioms CNNA.PaperEUnit.Arrival.dot_comm
#print axioms CNNA.PaperEUnit.Arrival.again
#print axioms CNNA.PaperEUnit.Arrival.collected
#print axioms CNNA.PaperEUnit.Arrival.pair_comm
#print axioms CNNA.PaperEUnit.Arrival.pair_plus
#print axioms CNNA.PaperEUnit.Arrival.pair_scale
#print axioms CNNA.PaperEUnit.Arrival.half_cancel
#print axioms CNNA.PaperEUnit.Arrival.separate
#print axioms CNNA.PaperEUnit.Arrival.ready_read
#print axioms CNNA.PaperEUnit.Arrival.test_change
#print axioms CNNA.PaperEUnit.Arrival.change_pair
#print axioms CNNA.PaperEUnit.Arrival.retained
#print axioms CNNA.PaperEUnit.Arrival.decode_packet
#print axioms CNNA.PaperEUnit.Arrival.recovered
#print axioms CNNA.PaperEUnit.Arrival.translation
#print axioms CNNA.PaperEUnit.Arrival.shift_at
#print axioms CNNA.PaperEUnit.Exchange.distinguish
#print axioms CNNA.PaperEUnit.Exchange.scale_balance
#print axioms CNNA.PaperEUnit.Exchange.retention_pos
#print axioms CNNA.PaperEUnit.Exchange.retention_lt
#print axioms CNNA.PaperEUnit.Exchange.level
#print axioms CNNA.PaperEUnit.Exchange.port_cos
#print axioms CNNA.PaperEUnit.Exchange.port_gain
#print axioms CNNA.PaperEUnit.Exchange.reserve_eq
#print axioms CNNA.PaperEUnit.Exchange.sine_pos
#print axioms CNNA.PaperEUnit.Exchange.sine_eq
#print axioms CNNA.PaperEUnit.Exchange.initial_contact
#print axioms CNNA.PaperEUnit.Exchange.armed
#print axioms CNNA.PaperEUnit.Exchange.gate_turn
#print axioms CNNA.PaperEUnit.Exchange.weight
#print axioms CNNA.PaperEUnit.Exchange.debit
#print axioms CNNA.PaperEUnit.Exchange.whole
#print axioms CNNA.PaperEUnit.Exchange.entries
#print axioms CNNA.PaperEUnit.Exchange.trade
#print axioms CNNA.PaperEUnit.Exchange.determinant
#print axioms CNNA.PaperEUnit.Exchange.indicator
#print axioms CNNA.PaperEUnit.Exchange.stored_part
#print axioms CNNA.PaperEUnit.Exchange.snapshot
#print axioms CNNA.PaperEUnit.Exchange.arm_snapshot
#print axioms CNNA.PaperEUnit.Exchange.three_turns
#print axioms CNNA.PaperEUnit.Exchange.positive
#print axioms CNNA.PaperEUnit.Exchange.strict
#print axioms CNNA.PaperEUnit.Exchange.decreases
#print axioms CNNA.PaperEUnit.Exchange.precision
#print axioms CNNA.PaperEUnit.Exchange.decay
#print axioms CNNA.PaperEUnit.Exchange.unitary_device
#print axioms CNNA.PaperEUnit.Exchange.prepare
#print axioms CNNA.PaperEUnit.Exchange.returned
#print axioms CNNA.PaperEUnit.Exchange.account_device
#print axioms CNNA.PaperEUnit.Exchange.untriggered
#print axioms CNNA.PaperEUnit.Cascade.split
#print axioms CNNA.PaperEUnit.Cascade.written_norm
#print axioms CNNA.PaperEUnit.Cascade.slot_norm
#print axioms CNNA.PaperEUnit.Cascade.slot_cost
#print axioms CNNA.PaperEUnit.Cascade.reserves
#print axioms CNNA.PaperEUnit.Cascade.reserve_identity
#print axioms CNNA.PaperEUnit.Cascade.before
#print axioms CNNA.PaperEUnit.Cascade.one_debit
#print axioms CNNA.PaperEUnit.Cascade.repeated
#print axioms CNNA.PaperEUnit.Cascade.marker_gain
#print axioms CNNA.PaperEUnit.Cascade.combined
#print axioms CNNA.PaperEUnit.Cascade.balance
#print axioms CNNA.PaperEUnit.Cascade.empty
#print axioms CNNA.PaperEUnit.Cascade.pure_debit
#print axioms CNNA.PaperEUnit.Cascade.funded
#print axioms CNNA.PaperEUnit.Cascade.before_cross
#print axioms CNNA.PaperEUnit.Cascade.after_cross
#print axioms CNNA.PaperEUnit.Cascade.low
#print axioms CNNA.PaperEUnit.Cascade.preserved
#print axioms CNNA.PaperEUnit.Cascade.copy_gain
#print axioms CNNA.PaperEUnit.Cascade.seat_balance
#print axioms CNNA.PaperEUnit.Cascade.copy_balance
#print axioms CNNA.PaperEUnit.Cascade.pad_tally
#print axioms CNNA.PaperEUnit.Cascade.copy_debit
#print axioms CNNA.PaperEUnit.Cascade.swap_iso
#print axioms CNNA.PaperEUnit.Cascade.fold_iso
#print axioms CNNA.PaperEUnit.Cascade.scale_dark
#print axioms CNNA.PaperEUnit.Cascade.iso_dark
#print axioms CNNA.PaperEUnit.Cascade.fold_pad
#print axioms CNNA.PaperEUnit.Cascade.path_dark
#print axioms CNNA.PaperEUnit.Cascade.vac_sum
#print axioms CNNA.PaperEUnit.Cascade.vac_scalar
#print axioms CNNA.PaperEUnit.Cascade.vac_inner
#print axioms CNNA.PaperEUnit.Cascade.inner_vac
#print axioms CNNA.PaperEUnit.Cascade.path_pair
#print axioms CNNA.PaperEUnit.Cascade.path_sum
#print axioms CNNA.PaperEUnit.Cascade.path_scalar
#print axioms CNNA.PaperEUnit.Cascade.linear_extension
#print axioms CNNA.PaperEUnit.Cascade.keep_vac
#print axioms CNNA.PaperEUnit.Cascade.single_path
#print axioms CNNA.PaperEUnit.Cascade.one_branch
#print axioms CNNA.PaperEUnit.Cascade.lit
#print axioms CNNA.PaperEUnit.Cascade.marginal
#print axioms CNNA.PaperEUnit.Cascade.joint
#print axioms CNNA.PaperEUnit.Cascade.coincident
#print axioms CNNA.PaperEUnit.Cascade.wire_vac
#print axioms CNNA.PaperEUnit.Cascade.drive_route
#print axioms CNNA.PaperEUnit.Cascade.start_pair
#print axioms CNNA.PaperEUnit.Cascade.output
#print axioms CNNA.PaperEUnit.Cascade.price
#print axioms CNNA.PaperEUnit.Cascade.path_lamp
#print axioms CNNA.PaperEUnit.Cascade.terminal
#print axioms CNNA.PaperEUnit.Cascade.copy_iso
#print axioms CNNA.PaperEUnit.Cascade.strand_dark
#print axioms CNNA.PaperEUnit.Cascade.strand_pair
#print axioms CNNA.PaperEUnit.Cascade.strand_sum
#print axioms CNNA.PaperEUnit.Cascade.strand_scalar
#print axioms CNNA.PaperEUnit.Cascade.pad_linear
#print axioms CNNA.PaperEUnit.Cascade.spread_pair
#print axioms CNNA.PaperEUnit.Cascade.spread_route
#print axioms CNNA.PaperEUnit.Cascade.edge_iso
#print axioms CNNA.PaperEUnit.Cascade.local_edge
#print axioms CNNA.PaperEUnit.Cascade.reversible
#print axioms CNNA.PaperEUnit.Cascade.restored
#print axioms CNNA.PaperEUnit.Cascade.reverse_roll
#print axioms CNNA.PaperEUnit.Cascade.roll_reverse
#print axioms CNNA.PaperEUnit.Cascade.pulse_pair
#print axioms CNNA.PaperEUnit.Cascade.pulse_inverse
#print axioms CNNA.PaperEUnit.Cascade.pulse_sum
#print axioms CNNA.PaperEUnit.Cascade.pulse_scale
#print axioms CNNA.PaperEUnit.Cascade.pulse_fires
#print axioms CNNA.PaperEUnit.Cascade.pulse_resets
#print axioms CNNA.PaperEUnit.Cascade.slot_flip
#print axioms CNNA.PaperEUnit.Cascade.slot_lamp
#print axioms CNNA.PaperEUnit.Cascade.strand_keep
#print axioms CNNA.PaperEUnit.Cascade.copy_branch
#print axioms CNNA.PaperEUnit.Cascade.copy_marginal
#print axioms CNNA.PaperEUnit.Cascade.copy_joint
#print axioms CNNA.PaperEUnit.Cascade.signal_keep
#print axioms CNNA.PaperEUnit.Cascade.copy_signal
#print axioms CNNA.PaperEUnit.Cascade.copy_initial
#print axioms CNNA.PaperEUnit.Cascade.first_unchanged
#print axioms CNNA.PaperEUnit.Exchange.port
#print axioms CNNA.PaperEUnit.Exchange.distance
#print axioms CNNA.PaperEUnit.Exchange.fringe
#print axioms CNNA.PaperEUnit.Exchange.erase
#print axioms CNNA.PaperEUnit.Exchange.actual
#print axioms CNNA.PaperEUnit.Exchange.sum_rows
#print axioms CNNA.PaperEUnit.Exchange.total_budget
#print axioms CNNA.PaperEUnit.Limits.prepared
#print axioms CNNA.PaperEUnit.Limits.seed_data
#print axioms CNNA.PaperEUnit.Limits.calibrated
#print axioms CNNA.PaperEUnit.Limits.frame
#print axioms CNNA.PaperEUnit.Limits.lower_data
#print axioms CNNA.PaperEUnit.Limits.cubic_tradeoff
#print axioms CNNA.PaperEUnit.Limits.leakage
#print axioms CNNA.PaperEUnit.Limits.test_line
#print axioms CNNA.PaperEUnit.Limits.line_value
#print axioms CNNA.PaperEUnit.Limits.sharp
#print axioms CNNA.PaperEUnit.Limits.cross
#print axioms CNNA.PaperEUnit.Limits.gram
#print axioms CNNA.PaperEUnit.Limits.realgram
#print axioms CNNA.PaperEUnit.Limits.norm_live
#print axioms CNNA.PaperEUnit.Limits.distance
#print axioms CNNA.PaperEUnit.Limits.no_extra
#print axioms CNNA.PaperEUnit.Limits.full_dark
#print axioms CNNA.PaperEUnit.Limits.record_self
#print axioms CNNA.PaperEUnit.Limits.gram_plane
#print axioms CNNA.PaperEUnit.Limits.gram_ready
#print axioms CNNA.PaperEUnit.Limits.live_cell
#print axioms CNNA.PaperEUnit.Limits.cell_lamp
#print axioms CNNA.PaperEUnit.Limits.cube_cell
#print axioms CNNA.PaperEUnit.Limits.point
#print axioms CNNA.PaperEUnit.Limits.overlap_plane
#print axioms CNNA.PaperEUnit.Limits.benefit
#print axioms CNNA.PaperEUnit.Limits.reverse_gap
#print axioms CNNA.PaperEUnit.Limits.separation
#print axioms CNNA.PaperEUnit.Limits.no_products
#print axioms CNNA.PaperEUnit.Tag.twiceF
#print axioms CNNA.PaperEUnit.Tag.reversible
#print axioms CNNA.PaperEUnit.Tag.proj_zero
#print axioms CNNA.PaperEUnit.Tag.off_zero
#print axioms CNNA.PaperEUnit.Tag.from_zero
#print axioms CNNA.PaperEUnit.Tag.onto_zero
#print axioms CNNA.PaperEUnit.Tag.off_input
#print axioms CNNA.PaperEUnit.Tag.ready_input
#print axioms CNNA.PaperEUnit.Tag.first
#print axioms CNNA.PaperEUnit.Tag.second
#print axioms CNNA.PaperEUnit.Tag.armed_off
#print axioms CNNA.PaperEUnit.Tag.armed_control
#print axioms CNNA.PaperEUnit.Tag.proj_test
#print axioms CNNA.PaperEUnit.Tag.off_test
#print axioms CNNA.PaperEUnit.Tag.mix_test
#print axioms CNNA.PaperEUnit.Tag.picked
#print axioms CNNA.PaperEUnit.Tag.proj_mix
#print axioms CNNA.PaperEUnit.Tag.off_mix
#print axioms CNNA.PaperEUnit.Tag.recover
#print axioms CNNA.PaperEUnit.Tag.twice
#print axioms CNNA.PaperEUnit.Tag.mix_sum
#print axioms CNNA.PaperEUnit.Tag.mix_scale
#print axioms CNNA.PaperEUnit.Tag.mix_pair
#print axioms CNNA.PaperEUnit.Limits.tangent
#print axioms CNNA.PaperEUnit.Limits.at_least
#print axioms CNNA.PaperEUnit.Tag.twiceV
#print axioms CNNA.PaperEUnit.Tag.sumV
#print axioms CNNA.PaperEUnit.Tag.scaleV
#print axioms CNNA.PaperEUnit.Tag.pairV
#print axioms CNNA.PaperEUnit.Tag.twiceB
#print axioms CNNA.PaperEUnit.Tag.sumB
#print axioms CNNA.PaperEUnit.Tag.scaleB
#print axioms CNNA.PaperEUnit.Tag.four
#print axioms CNNA.PaperEUnit.Tag.pairB
#print axioms CNNA.PaperEUnit.Limits.nn_sum
#print axioms CNNA.PaperEUnit.Limits.sum_pos
#print axioms CNNA.PaperEUnit.Limits.diff_nn
#print axioms CNNA.PaperEUnit.Limits.diff_pos
#print axioms CNNA.PaperEUnit.Limits.by_diff
#print axioms CNNA.PaperEUnit.Limits.drop_pos
#print axioms CNNA.PaperEUnit.Limits.young
#print axioms CNNA.PaperEUnit.Limits.tangent_piece
#print axioms CNNA.PaperEUnit.Exchange.faithful
#print axioms CNNA.PaperEUnit.Exchange.calibrated
#print axioms CNNA.PaperEUnit.Exchange.signal
#print axioms CNNA.PaperEUnit.Exchange.level_gain
#print axioms CNNA.PaperEUnit.Exchange.initial_form
#print axioms CNNA.PaperEUnit.Exchange.cold
#print axioms CNNA.PaperEUnit.Exchange.credit
#print axioms CNNA.PaperEUnit.Exchange.paid
#print axioms CNNA.PaperEUnit.Exchange.agreement
#print axioms CNNA.PaperEUnit.Exchange.select_iso
#print axioms CNNA.PaperEUnit.Exchange.silent_run
#print axioms CNNA.PaperEUnit.Exchange.selected
#print axioms CNNA.PaperEUnit.Exchange.line
#print axioms CNNA.PaperEUnit.Exchange.single
#print axioms CNNA.PaperEUnit.Exchange.paired
#print axioms CNNA.PaperEUnit.Exchange.amplified
#print axioms CNNA.PaperEUnit.Exchange.interferometer
#print axioms CNNA.PaperEUnit.Exchange.one_state
#print axioms CNNA.PaperEUnit.Exchange.one_visit
#print axioms CNNA.PaperEUnit.Exchange.lost_control
#print axioms CNNA.PaperEUnit.Exchange.limit_light
#print axioms CNNA.PaperEUnit.Exchange.vanish
#print axioms CNNA.PaperEUnit.Exchange.interior
#print axioms CNNA.PaperEUnit.Exchange.restored
#print axioms CNNA.PaperEUnit.Exchange.split
#print axioms CNNA.PaperEUnit.Exchange.ledger
#print axioms CNNA.PaperEUnit.Exchange.surviving
#print axioms CNNA.PaperEUnit.Exchange.newest
#print axioms CNNA.PaperEUnit.Exchange.at_age
#print axioms CNNA.PaperEUnit.Exchange.row
#print axioms CNNA.PaperEUnit.Exchange.report
#print axioms CNNA.PaperEUnit.Exchange.account
#print axioms CNNA.PaperEUnit.Exchange.factor
#print axioms CNNA.PaperEUnit.Exchange.cube
#print axioms CNNA.PaperEUnit.Exchange.compressed
#print axioms CNNA.PaperEUnit.Exchange.active
#print axioms CNNA.PaperEUnit.Exchange.increasing
#print axioms CNNA.PaperEUnit.Exchange.shortfall
#print axioms CNNA.PaperEUnit.Exchange.one
#print axioms CNNA.PaperEUnit.Exchange.reversible
#print axioms CNNA.PaperEUnit.Exchange.packet_form
#print axioms CNNA.PaperEUnit.Exchange.driven_live
#print axioms CNNA.PaperEUnit.Exchange.branches
"""

with tempfile.TemporaryDirectory(prefix="paper-e-") as work:
    wd = Path(work)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(wd)] + [str(Path(p).resolve()) for p in
                                     os.environ.get("LEAN_PATH","").split(os.pathsep) if p])
    log = []
    for m in order:
        source = (modules[m] if m in modules else parents[m]).read_bytes()
        if m == "JointStep":
            source = b"import Phase3_0261.CL288JointStep\n"
        (wd/(m+".lean")).write_bytes(source)
        output = run(["lean","-j2","-DwarningAsError=true","-o",m+".olean",m+".lean"],cwd=wd,env=env)
        if output.strip():
            raise SystemExit(f"{m}: unexpected compiler output\n{output}")
        log.append(m+" OK\n")
        print(m,flush=True)
    if not args.reuse_studies and not args.extension_only:
        report("upstream-order.log","".join(line for line in log if line.split()[0] in parents))
    report("build.log","".join(line for line in log if line.split()[0] in needed))
    names = [m for m in order if m in needed]
    audit = probe(names)
    if args.extension_only:
        audit = audit.split("#print axioms",1)[0] + audit.split("#print axioms CNNA.PaperEUnit.Source.no_independent_rail",1)[1]
    report("axioms.log",run(["lean","-j2","-DwarningAsError=true","--stdin"],
                           input=audit,cwd=wd,env=env))
    def replay_groups(label, selected, batch):
        check_env = dict(env, LEAN_NUM_THREADS="2")
        combined = []
        for i in range(0,len(selected),batch):
            group = selected[i:i+batch]
            output = run(["leanchecker","--verbose",*group],env=check_env,cwd=wd)
            if set(output.splitlines()) != {"replaying "+m for m in group}:
                raise SystemExit("Incomplete or unexpected kernel output for "+str(group))
            combined.append(output)
            print(output,end="",flush=True)
            if args.logs:
                (args.logs / (label+".partial")).write_text("".join(combined))
        if args.logs:
            (args.logs / (label+".partial")).replace(args.logs / label)
    replay_groups("kernel.log",names,4 if args.extension_only else 10)
    if args.extension_only:
        raise SystemExit(0)

    demo = here / "execproof" / "io"
    def execute(file, *args):
        return run(["lean","-j2","-DwarningAsError=true","--run",str(demo/file),*args],cwd=wd,env=env)
    import sys
    sample = execute("Demo.lean","21")
    if sample != (demo/"sample.csv").read_text():
        raise SystemExit("Executable trace differs from sample")
    report("contacts.csv",sample)
    more = execute("Demo.lean","64")
    (wd/"64.csv").write_text(more)
    ok = run([sys.executable,str(demo/"check_contacts.py")],cwd=wd,env=env)
    ok += run([sys.executable,str(demo/"check_contacts.py"),str(wd/"64.csv")],cwd=wd,env=env)
    for bound,expected in [("202","false"),("203","true")]:
        result = execute("Gain.lean","20",bound)
        if result.strip() != f"last_block=20 normalized_gain={bound} spaced={expected}":
            raise SystemExit("Gain test failed: "+result)
        ok += result
    report("executed.log",ok)

    # Separate local-calibration branch. Its modules are not included in the package count.
    local = checked("rigidity")
    if set(local).intersection(modules.keys() | parents.keys()) or "LocalApparatus" not in local:
        raise SystemExit("Local study collision or missing endpoint")
    rg = {}
    for k,p in local.items():
        deps = re.findall(r"^import\s+([\w.]+)",p.read_text(),re.M)
        if set(deps) - (local.keys() | parents.keys()):
            raise SystemExit("Unpinned calibration dependency at "+k)
        rg[k] = [d for d in deps if d in local]
    extra = list(TopologicalSorter(rg).static_order())
    for m in extra:
        (wd/(m+".lean")).write_bytes(local[m].read_bytes())
        out = run(["lean","-j2","-DwarningAsError=true","-o",m+".olean",m+".lean"],cwd=wd,env=env)
        if out.strip():
            raise SystemExit(f"{m}: unexpected compiler output\n{out}")
    verify = probe(extra).split("#print axioms",1)[0]
    for thm in ("threshold_rigidity","register_rigidity"):
        verify += "#print axioms CNNA.PaperECalibration."+thm+"\n"
    report("rigidity-axioms.log",run(["lean","-j2","-DwarningAsError=true","--stdin"],
                                     input=verify,cwd=wd,env=env))
    replay_groups("rigidity-kernel.log",extra,6)
