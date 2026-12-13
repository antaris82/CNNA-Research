import Phase3_0154.ExteriorFixedScale

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "nineZ" => (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))
local notation "nineQ" => ((TreeQ.ofZ nineZ) : QStar)

private def ffSiblingTrace : List (CNNAExterior.Letter × CNNAExterior.X) :=
    [
    (.outerL, (𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))), 𝟘)),
    (.base, ((TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))), 𝟘)),
    (.outerL, (-(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))), 𝟘)),
    (.childL, ((TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ (TreeN.succ TreeN.two))), 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))), 𝟘)),
    (.outerR, (-(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ TreeN.two))), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))), -(TreeZ.ofN (TreeN.succ TreeN.two)))),
    (.base, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), -(TreeZ.ofN (TreeN.succ TreeN.two)), -𝟙, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))), (TreeZ.ofN (TreeN.succ TreeN.two)))),
    (.childR, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), (TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))), -(TreeZ.ofN (TreeN.succ TreeN.two)))),
    (.outerL, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), -(TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.succ TreeN.two)))),
    (.childL, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), -(TreeZ.ofN (TreeN.succ TreeN.two)))),
    (.outerR, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.base, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), (TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.outerL, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), -(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.outerR, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), (TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.childR, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), -(TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.base, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), 𝟘, -(TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.outerR, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), 𝟘, (TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))))),
    (.outerL, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), 𝟘, -(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))))),
    (.childR, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ TreeN.two))), -(TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))))),
    (.base, (-(TreeZ.ofN (TreeN.succ TreeN.two)), -𝟙, -(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))))),
    (.outerR, ((TreeZ.ofN (TreeN.succ TreeN.two)), 𝟙, (TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))))),
    (.childL, (-(TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, -(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))))),
    (.outerL, ((TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, (TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))))),
    (.base, (𝟘, 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))))),
    (.outerR, (𝟘, 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘))
]

private theorem ff_sibling_trace_ok : CNNAExterior.TraceOK (𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘, 𝟘) ffSiblingTrace (𝟘, 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘) := by
    unfold ffSiblingTrace
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    exact CNNAExterior.TraceOK.nil _

theorem ff_closed_sibling : CNNAExterior.word.foldl p3exStepQ (𝟘, 𝟙, 𝟘, 𝟘, 𝟘) = (𝟘, 𝟘, -𝟙, 𝟘, 𝟘) := by
    have hs : ffScale nineQ (𝟘, 𝟙, 𝟘, 𝟘, 𝟘) = ffLift (𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘, 𝟘) := by
        simp only [ffScale,ffLift,mul_zero,mul_one] <;> rfl
    have h := ff_trace_sound ff_sibling_trace_ok _ nineQ ff_nine_ne_zero hs
    have hw : ffSiblingTrace.map Prod.fst = CNNAExterior.word := rfl
    rw [hw] at h
    apply ffScale_cancel nineQ ff_nine_ne_zero
    exact h.trans (by
        simp only [ffScale,ffLift,mul_zero,mul_one,mul_neg,ff_ofZ_neg] <;> rfl)

def ffSiblingState (n : TreeN) : CNNAExterior.X :=
    CNNAExterior.traceAt (𝟘,nineZ,𝟘,𝟘,𝟘) ffSiblingTrace n

theorem ff_sibling_scaled_prefix (n : TreeN) :
    ffScale nineQ ((WordPre.takeT n CNNAExterior.word).foldl p3exStepQ (𝟘,𝟙,𝟘,𝟘,𝟘)) =
      ffLift (ffSiblingState n) := by
    have hs : ffScale nineQ (𝟘,𝟙,𝟘,𝟘,𝟘) = ffLift (𝟘,nineZ,𝟘,𝟘,𝟘) := by
        simp only [ffScale,ffLift,mul_zero,mul_one] <;> rfl
    have h := ff_trace_prefix_sound ff_sibling_trace_ok _ nineQ ff_nine_ne_zero hs n
    have hw : ffSiblingTrace.map Prod.fst = CNNAExterior.word := rfl
    rw [hw] at h
    exact h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_closed_sibling
#print axioms LocalStar.Rootless.ff_sibling_scaled_prefix
