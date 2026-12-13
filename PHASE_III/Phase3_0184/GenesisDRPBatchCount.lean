import Phase3_0183.GenesisDRPCountBridge

open CSR CRing TField TOField
namespace LocalStar.Rootless

local notation "castN" => (natCast : TreeN → QStar)

def ffDRPBatchCount (r s : QStar) (xs ys : List QStar) : (TreeN × QStar) × (TreeN × QStar) :=
    (ffDRPCountTrain r xs, ffDRPCountTrain s ys)

theorem ff_drp_batch_count_balance (r s : QStar) (xs ys : List QStar)
    (hr : 𝟘 ≤ r) (hr₁ : r < 𝟙) (hs : 𝟘 ≤ s) (hs₁ : s < 𝟙)
    (hx : ∀ a ∈ xs, 𝟘 ≤ a) (hy : ∀ a ∈ ys, 𝟘 ≤ a) :
    let v := ffDRPBatchCount r s xs ys
    (castN v.1.1 + v.1.2 = r + ffDRPCountInputSum xs ∧ 𝟘 ≤ v.1.2 ∧ v.1.2 < 𝟙) ∧
    (castN v.2.1 + v.2.2 = s + ffDRPCountInputSum ys ∧ 𝟘 ≤ v.2.2 ∧ v.2.2 < 𝟙) :=
    ⟨ff_drp_count_train_balance xs r hr hr₁ hx, ff_drp_count_train_balance ys s hs hs₁ hy⟩

theorem ff_drp_batch_count_bracket (r s : QStar) (xs ys : List QStar)
    (hr : 𝟘 ≤ r) (hr₁ : r < 𝟙) (hs : 𝟘 ≤ s) (hs₁ : s < 𝟙)
    (hx : ∀ a ∈ xs, 𝟘 ≤ a) (hy : ∀ a ∈ ys, 𝟘 ≤ a) :
    let v := ffDRPBatchCount r s xs ys
    (ffDRPCountInputSum xs ≤ castN v.1.1 + 𝟙 ∧ castN v.1.1 ≤ ffDRPCountInputSum xs + 𝟙) ∧
    (ffDRPCountInputSum ys ≤ castN v.2.1 + 𝟙 ∧ castN v.2.1 ≤ ffDRPCountInputSum ys + 𝟙) :=
    ⟨ff_drp_count_train_bracket xs r hr hr₁ hx, ff_drp_count_train_bracket ys s hs hs₁ hy⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffDRPBatchCount
#print axioms LocalStar.Rootless.ff_drp_batch_count_balance
#print axioms LocalStar.Rootless.ff_drp_batch_count_bracket
