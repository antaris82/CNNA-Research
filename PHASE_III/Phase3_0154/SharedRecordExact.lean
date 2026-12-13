import Phase3_0154.SharedRecordCore

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "nineZ" => (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))
local notation "nineQ" => ((TreeQ.ofZ nineZ) : QStar)
local notation "sixQ" => (((𝟙+𝟙)+𝟙)*(𝟙+𝟙) : QStar)
local notation "zQ" => (TreeQ.ofZ : TreeZ → QStar)

def ffSharedRoot : CNNAExterior.X := (𝟙, 𝟘, 𝟘, 𝟘, 𝟘)
def ffSharedLeft : CNNAExterior.X := (𝟘, 𝟙, 𝟘, 𝟘, 𝟘)
def ffSharedPlus : CNNAExterior.X := ((TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))), 𝟙, 𝟙, (-(TreeZ.ofN (TreeN.two * (TreeN.succ TreeN.two)))), (-(TreeZ.ofN (TreeN.two * (TreeN.succ TreeN.two)))))
def ffSharedMinus : CNNAExterior.X := ((TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))), (-𝟙), (-𝟙), (TreeZ.ofN (TreeN.two * (TreeN.succ TreeN.two))), (TreeZ.ofN (TreeN.two * (TreeN.succ TreeN.two))))
def ffSharedDark (phase : Bool) : CNNAExterior.X :=
    if phase then ffSharedPlus else ffSharedMinus

def ffSharedRepeat : TreeN → List CNNAExterior.Letter
    | [] => []
    | _::n => ffSharedRepeat n ++ ffSharedWord

private def ffSharedTraceRoot : List (CNNAExterior.Letter × CNNAExterior.X) :=
    [
      (.outerL, ((-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))), 𝟘, 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘)),
      (.outerR, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
      (.base, ((TreeZ.ofN (TreeN.two * (TreeN.succ TreeN.two))), (-(TreeZ.ofN (TreeN.succ TreeN.two))), (TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))),
      (.outerL, ((-(TreeZ.ofN (TreeN.two * (TreeN.succ TreeN.two)))), (TreeZ.ofN (TreeN.succ TreeN.two)), (-(TreeZ.ofN (TreeN.succ TreeN.two))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
      (.outerR, ((TreeZ.ofN (TreeN.two * (TreeN.succ TreeN.two))), (-(TreeZ.ofN (TreeN.succ TreeN.two))), (TreeZ.ofN (TreeN.succ TreeN.two)), (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
      (.base, ((TreeZ.ofN (TreeN.succ TreeN.two)), (-(TreeZ.ofN (TreeN.two * (TreeN.succ TreeN.two)))), (TreeZ.ofN (TreeN.two * (TreeN.succ TreeN.two))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))
    ]

private theorem ff_shared_trace_root : CNNAExterior.TraceOK (CNNAExterior.scaleZ nineZ ffSharedRoot) ffSharedTraceRoot ((TreeZ.ofN (TreeN.succ TreeN.two)), (-(TreeZ.ofN (TreeN.two * (TreeN.succ TreeN.two)))), (TreeZ.ofN (TreeN.two * (TreeN.succ TreeN.two))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) := by
    unfold ffSharedTraceRoot
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    exact CNNAExterior.TraceOK.nil _

private theorem ff_shared_prefix_root (b : Bool) (n : TreeN) :
    sixQ * (nineQ * ffSharedCoordinate b (WordPre.takeT n (ffSharedRepeat TreeN.two)) ffSharedRoot) =
      zQ (ffSharedNumerator b (CNNAExterior.traceAt (CNNAExterior.scaleZ nineZ ffSharedRoot) ffSharedTraceRoot n)) := by
    have h := ff_trace_prefix_sound ff_shared_trace_root (ffLift ffSharedRoot) nineQ ff_nine_ne_zero
      (ff_lift_scale nineZ ffSharedRoot).symm n
    have hw : ffSharedTraceRoot.map Prod.fst = ffSharedRepeat TreeN.two := rfl
    rw [hw] at h
    exact ff_shared_read_scaled b _ nineQ _ h

private def ffSharedTraceLeft : List (CNNAExterior.Letter × CNNAExterior.X) :=
    [
      (.outerL, (𝟘, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))), 𝟘, (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two))))), 𝟘)),
      (.outerR, (𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, (-(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two)))))), 𝟘)),
      (.base, ((-(TreeZ.ofN (TreeN.succ TreeN.two))), (TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two))))), 𝟘)),
      (.outerL, ((TreeZ.ofN (TreeN.succ TreeN.two)), (-(TreeZ.ofN (TreeN.succ TreeN.two))), 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))), 𝟘)),
      (.outerR, ((-(TreeZ.ofN (TreeN.succ TreeN.two))), (TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, (-(TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two))))))), (-(TreeZ.ofN (TreeN.succ TreeN.two))))),
      (.base, ((-(TreeZ.ofN (TreeN.two * (TreeN.succ TreeN.two)))), (-(TreeZ.ofN (TreeN.two * TreeN.two))), (-𝟙), (TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))), (TreeZ.ofN (TreeN.succ TreeN.two))))
    ]

private theorem ff_shared_trace_left : CNNAExterior.TraceOK (CNNAExterior.scaleZ nineZ ffSharedLeft) ffSharedTraceLeft ((-(TreeZ.ofN (TreeN.two * (TreeN.succ TreeN.two)))), (-(TreeZ.ofN (TreeN.two * TreeN.two))), (-𝟙), (TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))), (TreeZ.ofN (TreeN.succ TreeN.two))) := by
    unfold ffSharedTraceLeft
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    exact CNNAExterior.TraceOK.nil _

private theorem ff_shared_prefix_left (b : Bool) (n : TreeN) :
    sixQ * (nineQ * ffSharedCoordinate b (WordPre.takeT n (ffSharedRepeat TreeN.two)) ffSharedLeft) =
      zQ (ffSharedNumerator b (CNNAExterior.traceAt (CNNAExterior.scaleZ nineZ ffSharedLeft) ffSharedTraceLeft n)) := by
    have h := ff_trace_prefix_sound ff_shared_trace_left (ffLift ffSharedLeft) nineQ ff_nine_ne_zero
      (ff_lift_scale nineZ ffSharedLeft).symm n
    have hw : ffSharedTraceLeft.map Prod.fst = ffSharedRepeat TreeN.two := rfl
    rw [hw] at h
    exact ff_shared_read_scaled b _ nineQ _ h

private def ffSharedTracePlus : List (CNNAExterior.Letter × CNNAExterior.X) :=
    [
      (.outerL, ((-(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))), (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two)))))))))),
      (.outerR, ((TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two))))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (-(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two))))))))), (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two))))))))))))),
      (.base, ((TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two)))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))), (TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two)))))))), (-(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two)))))))))))))),
      (.outerL, ((-(TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two))))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two))))))))), (TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two))))))), (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two))))))))))))),
      (.outerR, ((TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two)))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))), (TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two)))))))), (-(TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))))))),
      (.base, ((TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))))), (TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two)))))))))), (TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two))))))), (-(TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))))))))
    ]

private theorem ff_shared_trace_plus : CNNAExterior.TraceOK (CNNAExterior.scaleZ nineZ ffSharedPlus) ffSharedTracePlus ((TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))))), (TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two)))))))))), (TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two))))))), (-(TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))))))) := by
    unfold ffSharedTracePlus
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    exact CNNAExterior.TraceOK.nil _

private theorem ff_shared_prefix_plus (b : Bool) (n : TreeN) :
    sixQ * (nineQ * ffSharedCoordinate b (WordPre.takeT n (ffSharedRepeat TreeN.two)) ffSharedPlus) =
      zQ (ffSharedNumerator b (CNNAExterior.traceAt (CNNAExterior.scaleZ nineZ ffSharedPlus) ffSharedTracePlus n)) := by
    have h := ff_trace_prefix_sound ff_shared_trace_plus (ffLift ffSharedPlus) nineQ ff_nine_ne_zero
      (ff_lift_scale nineZ ffSharedPlus).symm n
    have hw : ffSharedTracePlus.map Prod.fst = ffSharedRepeat TreeN.two := rfl
    rw [hw] at h
    exact ff_shared_read_scaled b _ nineQ _ h

private def ffSharedTraceMinus : List (CNNAExterior.Letter × CNNAExterior.X) :=
    [
      (.outerL, ((-(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two))))))))))), (-(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two))))))))))),
      (.outerR, ((TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two))))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))), (-(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two)))))))))))), (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two)))))))))),
      (.base, ((TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two)))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two))))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two))))))))))), (-(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two))))))))))),
      (.outerL, ((-(TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two))))))))), (TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two)))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))), (TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))))), (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two)))))))))),
      (.outerR, ((TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two)))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two))))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (-(TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two))))))))), (TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two))))))))),
      (.base, ((TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two))))))))))), (TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two))))))), (TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))))), (-(TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two))))))))))
    ]

private theorem ff_shared_trace_minus : CNNAExterior.TraceOK (CNNAExterior.scaleZ nineZ ffSharedMinus) ffSharedTraceMinus ((TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ TreeN.two))))))), (-(TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two))))))))))), (TreeZ.ofN (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two))))))), (TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))))), (-(TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ TreeN.two))))))))) := by
    unfold ffSharedTraceMinus
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    exact CNNAExterior.TraceOK.nil _

private theorem ff_shared_prefix_minus (b : Bool) (n : TreeN) :
    sixQ * (nineQ * ffSharedCoordinate b (WordPre.takeT n (ffSharedRepeat TreeN.two)) ffSharedMinus) =
      zQ (ffSharedNumerator b (CNNAExterior.traceAt (CNNAExterior.scaleZ nineZ ffSharedMinus) ffSharedTraceMinus n)) := by
    have h := ff_trace_prefix_sound ff_shared_trace_minus (ffLift ffSharedMinus) nineQ ff_nine_ne_zero
      (ff_lift_scale nineZ ffSharedMinus).symm n
    have hw : ffSharedTraceMinus.map Prod.fst = ffSharedRepeat TreeN.two := rfl
    rw [hw] at h
    exact ff_shared_read_scaled b _ nineQ _ h

theorem ff_shared_root_begins_dark (b : Bool) :
    ffSharedCoordinate b [] ffSharedRoot = 𝟘 := by
    cases b
    · apply ff_shared_unscale_zero
      exact ff_shared_prefix_root false TreeN.zero
    · apply ff_shared_unscale_zero
      exact ff_shared_prefix_root true TreeN.zero

theorem ff_shared_root_both (b : Bool) :
    ffSharedCoordinate b ffSharedWord ffSharedRoot = zQ (if b then (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) else (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))*inv ffSharedDen := by
    cases b
    · apply ff_shared_unscale
      exact ff_shared_prefix_root false (TreeN.succ TreeN.two)
    · apply ff_shared_unscale
      exact ff_shared_prefix_root true (TreeN.succ TreeN.two)

theorem ff_shared_dark_begins_dark (b phase : Bool) :
    ffSharedCoordinate b [] (ffSharedDark phase) = 𝟘 := by
    cases b <;> cases phase
    · apply ff_shared_unscale_zero
      exact ff_shared_prefix_minus false TreeN.zero
    · apply ff_shared_unscale_zero
      exact ff_shared_prefix_plus false TreeN.zero
    · apply ff_shared_unscale_zero
      exact ff_shared_prefix_minus true TreeN.zero
    · apply ff_shared_unscale_zero
      exact ff_shared_prefix_plus true TreeN.zero

theorem ff_shared_dark_other (phase : Bool) :
    ffSharedCoordinate (!phase) ffSharedWord (ffSharedDark phase) = 𝟘 := by
    cases phase
    · apply ff_shared_unscale_zero
      exact ff_shared_prefix_minus true (TreeN.succ TreeN.two)
    · apply ff_shared_unscale_zero
      exact ff_shared_prefix_plus false (TreeN.succ TreeN.two)

theorem ff_shared_dark_selected (phase : Bool) :
    ffSharedCoordinate phase ffSharedWord (ffSharedDark phase) = zQ (if phase then (TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))))))) else (-(TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two))))))))))))*inv ffSharedDen := by
    cases phase
    · apply ff_shared_unscale
      exact ff_shared_prefix_minus false (TreeN.succ TreeN.two)
    · apply ff_shared_unscale
      exact ff_shared_prefix_plus true (TreeN.succ TreeN.two)

theorem ff_shared_left_no_right_first  :
    ffSharedCoordinate true ffSharedWord ffSharedLeft = 𝟘 := by
    apply ff_shared_unscale_zero
    exact ff_shared_prefix_left true (TreeN.succ TreeN.two)

theorem ff_shared_left_to_right  :
    ffSharedCoordinate true (ffSharedRepeat TreeN.two) ffSharedLeft = zQ (-(TreeZ.ofN (TreeN.succ TreeN.two)))*inv ffSharedDen := by
    apply ff_shared_unscale
    exact ff_shared_prefix_left true (TreeN.two * (TreeN.succ TreeN.two))

theorem ff_shared_dark_other_second (phase : Bool) :
    ffSharedCoordinate (!phase) (ffSharedRepeat TreeN.two) (ffSharedDark phase) = zQ (if phase then (-(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two))))))))))) else (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two)))))))))))*inv ffSharedDen := by
    cases phase
    · apply ff_shared_unscale
      exact ff_shared_prefix_minus true (TreeN.two * (TreeN.succ TreeN.two))
    · apply ff_shared_unscale
      exact ff_shared_prefix_plus false (TreeN.two * (TreeN.succ TreeN.two))

def ffSharedOdd (x : P3exQ) : Prop :=
    x.2.2.1 = -x.2.1 ∧ x.2.2.2.2 = -x.2.2.2.1

theorem ff_shared_odd_round (x : P3exQ) (h : ffSharedOdd x) :
    ffSharedOdd (ffSharedWord.foldl p3exStepQ x) := by
    obtain ⟨a,b,c,u,v⟩ := x
    change c = -b ∧ v = -u at h
    obtain ⟨hc,hv⟩ := h
    subst c
    subst v
    let w : QStar := ((𝟙+𝟙)*(a*inv (𝟙+𝟙)+(b+u))) + -u
    have hs : ([CNNAExterior.Letter.outerL,.outerR] : List CNNAExterior.Letter).foldl p3exStepQ (a,b,-b,u,-u) = (a,b,-b,-w,w) := by
        simp only [List.foldl_cons,List.foldl_nil,p3exStepQ,w,neg_neg,neg_mul,mul_neg]
    change ffSharedOdd (p3exStepQ (([CNNAExterior.Letter.outerL,.outerR] : List CNNAExterior.Letter).foldl p3exStepQ (a,b,-b,u,-u)) .base)
    rw [hs]
    constructor
    · change (𝟙+𝟙)*(-b+w*r248CEnergy TreeN.zero TreeN.two)+ -(-b) =
          -((𝟙+𝟙)*(b+(-w)*r248CEnergy TreeN.zero TreeN.two)+ -b)
      have hz : - (b+(-w)*r248CEnergy TreeN.zero TreeN.two) = -b+w*r248CEnergy TreeN.zero TreeN.two := by
        rw [neg_add,neg_mul,neg_neg]
      rw [neg_add,neg_neg,← mul_neg,hz]
    · exact (neg_neg _).symm

theorem ff_shared_root_odd_all (n : TreeN) :
    ffSharedOdd ((ffSharedRepeat n).foldl p3exStepQ (ffLift ffSharedRoot)) := by
    induction n with
    | nil => exact ⟨rfl,rfl⟩
    | cons _ n ih =>
        rw [ffSharedRepeat,List.foldl_append]
        exact ff_shared_odd_round _ ih

theorem ff_shared_root_opposite_all (n : TreeN) :
    ffSharedCoordinate true (ffSharedRepeat n) ffSharedRoot =
      -ffSharedCoordinate false (ffSharedRepeat n) ffSharedRoot := by
    let x := (ffSharedRepeat n).foldl p3exStepQ (ffLift ffSharedRoot)
    obtain ⟨h₁,h₂⟩ := ff_shared_root_odd_all n
    change x.2.2.1+x.2.2.2.2*r248CEnergy TreeN.zero TreeN.two =
      -(x.2.1+x.2.2.2.1*r248CEnergy TreeN.zero TreeN.two)
    rw [h₁,h₂,neg_mul,neg_add]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_shared_root_begins_dark
#print axioms LocalStar.Rootless.ff_shared_root_both
#print axioms LocalStar.Rootless.ff_shared_dark_begins_dark
#print axioms LocalStar.Rootless.ff_shared_dark_other
#print axioms LocalStar.Rootless.ff_shared_dark_selected
#print axioms LocalStar.Rootless.ff_shared_left_no_right_first
#print axioms LocalStar.Rootless.ff_shared_left_to_right
#print axioms LocalStar.Rootless.ff_shared_dark_other_second
#print axioms LocalStar.Rootless.ff_shared_odd_round
#print axioms LocalStar.Rootless.ff_shared_root_odd_all
#print axioms LocalStar.Rootless.ff_shared_root_opposite_all
