#!/usr/bin/env python3
"""CL-104 mutation controls: single-statement mutations of the sealed sources; each must be rejected.
Rejection of a mutated proof is a sensitivity control only, not a disproof of the mutated statement."""
import pathlib, subprocess, sys, os
A = pathlib.Path('CL104TwoTick.lean').read_text(); O = pathlib.Path('CL104Outlet.lean').read_text()
MUTS = [
 ('M1_rot_u_beta_sign', 'O', "(S p (cl104Beta b) (ffLateralOut p g o)) := by\n  apply omegaHaarCompletion_pair_ext p", "(S p (-cl104Beta b) (ffLateralOut p g o)) := by\n  apply omegaHaarCompletion_pair_ext p"),
 ('M2_step_u_wrong_slot', 'O', "(S p (cl104Beta b) (ffLateralOut p g (TreeN.succ o))) := by\n  unfold ewBridgeOutletStep\n  rw [cl104_rot_u", "(S p (cl104Beta b) (ffLateralOut p g o)) := by\n  unfold ewBridgeOutletStep\n  rw [cl104_rot_u"),
 ('M3_tail_energy_full', 'O', "      𝟙 + -(cl104Pow (cl104A b) n * cl104Pow (cl104A b) n) := by\n  have h := cl104_orbit_pair", "      𝟙 := by\n  have h := cl104_orbit_pair"),
 ('M4_autocorr_bwd_shift', 'O', "(cl104OrbitInv p g k b n (cl104U p g k)) = cl104Pow (cl104A b) n := by", "(cl104OrbitInv p g k b n (cl104U p g k)) = cl104Pow (cl104A b) (TreeN.succ n) := by"),
 ('M5_gram_bwd_no_hyp', 'O', "theorem cl104_gram_bwd (b m n : TreeN) (h : m ≠ n) :", "theorem cl104_gram_bwd (b m n : TreeN) (h : True) :"),
 ('M6_bernoulli_zero', 'O', "    cl104PowQ (𝟙 + -t) n * (𝟙 + natCast n * t) ≤ 𝟙 := by", "    cl104PowQ (𝟙 + -t) n * (𝟙 + natCast n * t) ≤ 𝟘 := by"),
 ('M7_incoming_dark', 'O', "    Cut (ewBridgeOutletStep p g k b (ffLateralOut p g o)) = S p (-cl104Beta b) (cl104U p g k) ∧", "    Cut (ewBridgeOutletStep p g k b (ffLateralOut p g o)) = Z p ∧"),
 ('M8_return_witness_sign', 'A', "(Ch p b c 𝟘 𝟙))) = (-cl104Beta b, 𝟘) ∧", "(Ch p b c 𝟘 𝟙))) = (cl104Beta b, 𝟘) ∧"),
 ('M9_final_read_no_contrast', 'A', "      Ch p b c ((cl104A b * cl104A b + -(cl104Beta b * cl104Beta b)) * x) 𝟘 := by", "      Ch p b c ((cl104A b * cl104A b) * x) 𝟘 := by"),
 ('M10_no_return_without_out', 'O', "theorem cl104_no_return (b : TreeN) (y : H p) (hy : cl104Out p g k y) (m : TreeN) :", "theorem cl104_no_return (b : TreeN) (y : H p) (hy : True) (m : TreeN) :"),
 ('M11_commuting_step', 'O', "    Cut (ewBridgeOutletStep p g k b (cl104U p g k)) ≠ ewBridgeOutletStep p g k b (Cut (cl104U p g k)) := by", "    Cut (ewBridgeOutletStep p g k b (cl104U p g k)) = ewBridgeOutletStep p g k b (Cut (cl104U p g k)) := by"),
]
env = dict(os.environ, LEAN_PATH=os.getcwd() + ':' + pathlib.Path(sys.argv[1]).read_text().strip())
os.makedirs('mut', exist_ok=True); bad = 0
print(__doc__.strip())
for name, which, old, new in MUTS:
    src = O if which == 'O' else A
    assert src.count(old) == 1, name
    f = pathlib.Path('mut') / (name + '.lean'); f.write_text(src.replace(old, new))
    r = subprocess.run(['lean', '--root=' + os.getcwd(), str(f)], env=env, capture_output=True, text=True, timeout=1800)
    first = next((l for l in (r.stdout + r.stderr).splitlines() if 'error' in l), '')[:150]
    print(f"{name}: exit={r.returncode} {'REJECTED' if r.returncode != 0 else 'ACCEPTED (control failed)'} {first}")
    bad += r.returncode == 0
print(f"controls={len(MUTS)} accepted_mutations={bad}")
sys.exit(1 if bad else 0)
