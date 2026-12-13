import Phase3_0154.ExteriorFixedScale

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "nineZ" => (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))
local notation "nineQ" => ((TreeQ.ofZ nineZ) : QStar)

private def ffRightTrace : List (CNNAExterior.Letter × CNNAExterior.X) :=
    [
    (.outerR, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘, 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.outerL, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.base, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), -(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.outerR, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), (TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.base, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.outerL, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), (TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.childR, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), 𝟘, (TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.outerR, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), 𝟘, -(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))))),
    (.childL, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), 𝟙, (TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))))),
    (.base, (-(TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ TreeN.two))), (TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))))),
    (.outerL, ((TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ TreeN.two))), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))))),
    (.childR, (-(TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, -(TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))))),
    (.outerR, ((TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, (TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))))),
    (.base, (𝟘, 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))))),
    (.outerR, (𝟘, 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘))
]

private theorem ff_right_trace_ok : CNNAExterior.TraceOK ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘, 𝟘, 𝟘) ffRightTrace (𝟘, 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘) := by
    unfold ffRightTrace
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

theorem ff_closed_right : CNNAExterior.descentRight.foldl p3exStepQ (𝟙, 𝟘, 𝟘, 𝟘, 𝟘) = (𝟘, 𝟘, -𝟙, 𝟘, 𝟘) := by
    have hs : ffScale nineQ (𝟙, 𝟘, 𝟘, 𝟘, 𝟘) = ffLift ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘, 𝟘, 𝟘) := by
        simp only [ffScale,ffLift,mul_zero,mul_one] <;> rfl
    have h := ff_trace_sound ff_right_trace_ok _ nineQ ff_nine_ne_zero hs
    have hw : ffRightTrace.map Prod.fst = CNNAExterior.descentRight := rfl
    rw [hw] at h
    apply ffScale_cancel nineQ ff_nine_ne_zero
    exact h.trans (by
        simp only [ffScale,ffLift,mul_zero,mul_one,mul_neg,ff_ofZ_neg] <;> rfl)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_closed_right
