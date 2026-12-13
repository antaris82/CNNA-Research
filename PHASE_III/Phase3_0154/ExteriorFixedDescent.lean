import Phase3_0154.ExteriorFixedScale

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "nineZ" => (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))
local notation "nineQ" => ((TreeQ.ofZ nineZ) : QStar)

private def ffDescentTrace : List (CNNAExterior.Letter × CNNAExterior.X) :=
    [
    (.outerL, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘)),
    (.outerR, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.base, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), -(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.outerL, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), (TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.base, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),
    (.outerR, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), -(TreeZ.ofN (TreeN.succ TreeN.two)))),
    (.childL, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), -(TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), (TreeZ.ofN (TreeN.succ TreeN.two)))),
    (.outerL, ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), (TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))), -(TreeZ.ofN (TreeN.succ TreeN.two)))),
    (.childR, (-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))), -(TreeZ.ofN (TreeN.succ TreeN.two)), -𝟙, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))), (TreeZ.ofN (TreeN.succ TreeN.two)))),
    (.base, (-(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ (TreeN.succ TreeN.two))), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))), -(TreeZ.ofN (TreeN.succ TreeN.two)))),
    (.outerR, ((TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ (TreeN.succ TreeN.two))), 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))), 𝟘)),
    (.childL, (-(TreeZ.ofN (TreeN.succ TreeN.two)), (TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))), 𝟘)),
    (.outerL, ((TreeZ.ofN (TreeN.succ TreeN.two)), -(TreeZ.ofN (TreeN.succ TreeN.two)), 𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))), 𝟘)),
    (.base, (𝟘, -(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))), 𝟘)),
    (.outerL, (𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘, 𝟘))
]

private theorem ff_descent_trace_ok : CNNAExterior.TraceOK ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘, 𝟘, 𝟘) ffDescentTrace (𝟘, (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘, 𝟘) := by
    unfold ffDescentTrace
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

theorem ff_closed_descent : CNNAExterior.descent.foldl p3exStepQ (𝟙, 𝟘, 𝟘, 𝟘, 𝟘) = (𝟘, 𝟙, 𝟘, 𝟘, 𝟘) := by
    have hs : ffScale nineQ (𝟙, 𝟘, 𝟘, 𝟘, 𝟘) = ffLift ((TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))), 𝟘, 𝟘, 𝟘, 𝟘) := by
        simp only [ffScale,ffLift,mul_zero,mul_one] <;> rfl
    have h := ff_trace_sound ff_descent_trace_ok _ nineQ ff_nine_ne_zero hs
    have hw : ffDescentTrace.map Prod.fst = CNNAExterior.descent := rfl
    rw [hw] at h
    apply ffScale_cancel nineQ ff_nine_ne_zero
    exact h.trans (by
        simp only [ffScale,ffLift,mul_zero,mul_one] <;> rfl)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_closed_descent
