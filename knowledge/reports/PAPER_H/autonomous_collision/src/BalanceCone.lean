import CollisionPhase

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.CollisionPhase
namespace CNNA.BalanceCone

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def energy (x y : Mode) : F := x.e+y.e
def momentum (x y : Mode) : F := x.p+y.p
def form (a b : F) : F := (a+b)*(a+ -b)
def causal (a b : F) : Prop := 𝟘 ≤ a+b ∧ 𝟘 ≤ a+ -b
def future (a b : F) : Prop := 𝟘 < a+b ∧ 𝟘 < a+ -b

theorem expand (x y : Mode) :
        form (energy x y) (momentum x y) = m2 x + m2 y + (gram x y + gram x y) := by
    let A := PE.var o
    let B := PE.var (s o)
    let C := PE.var (s (s o))
    let D := PE.var (s (s (s o)))
    let R := A*C+ -(B*D)
    exact polyCheck_sound (lookup [x.e,x.p,y.e,y.p]) (show polyCheck
        ((A+C+(B+D))*(A+C+ -(B+D)))
        ((A*A+ -(B*B))+(C*C+ -(D*D))+(R+R)) = true from by decide +kernel)

theorem total_product {x y u v : Mode} (h : Match x y u v) (hx : valid x) (hy : valid y)
        (hu : valid u) (hv : valid v) :
        form (energy x y) (momentum x y) = form (energy u v) (momentum u v) := by
    rw [expand,expand u v,mass x hx,mass y hy,mass u hu,mass v hv,h.first,h.second,invariant h]

theorem defect_square {a p b q : F} (h : form a p = form b q) :
        (b+q)*((p+ -q)*(p+ -q)+ -((a+ -b)*(a+ -b))) =
            ((a+p)+ -(b+q))*((a+p)+ -(b+q))*(a+ -p) := by
    have hh : (b+q)*((p+ -q)*(p+ -q)+ -((a+ -b)*(a+ -b))) =
            ((a+p)+ -(b+q))*((a+p)+ -(b+q))*(a+ -p)+
            ((a+p)+ -(b+q))*(form b q+ -form a p) := by
        let A := PE.var o
        let P := PE.var (s o)
        let B := PE.var (s (s o))
        let Q := PE.var (s (s (s o)))
        let R := A+P+ -(B+Q)
        exact polyCheck_sound (lookup [a,p,b,q]) (show polyCheck
            ((B+Q)*((P+ -Q)*(P+ -Q)+ -((A+ -B)*(A+ -B))))
            ((R*R)*(A+ -P)+R*((B+Q)*(B+ -Q)+ -((A+P)*(A+ -P)))) = true from by decide +kernel)
    rw [hh,h,add_neg_cancel,mul_zero,add_zero]

theorem ordered_equal {a b c d : F} (h : a*b = c*d) (hb : 𝟘 < b) (hc : 𝟘 < c)
        (ha : c ≤ a) (hd : d ≤ b) : a = c ∧ b = d := by
    have hl := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hb) ha
    rw [mul_comm b c,mul_comm b a,h] at hl
    have he := TreeR.le_antisymm hl (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hc) hd)
    exact ⟨TreeR.mul_left_cancel_of_apart (Or.inr hb) (by rw [mul_comm b a,h,mul_comm b c,he]),
        TreeR.mul_left_cancel_of_apart (Or.inr hc) he⟩

theorem causal_equal {a p b q : F} (h : form a p = form b q) (ha : future a p) (hb : future b q)
        (hc : causal (a+ -b) (p+ -q)) : a = b ∧ p = q := by
    obtain ⟨hl,hr⟩ := hc
    rw [add_add_add_comm,← neg_add] at hl
    rw [neg_add,add_add_add_comm,← neg_add] at hr
    obtain ⟨hp,hm⟩ := ordered_equal h ha.2 hb.1 (c109_le_of_sub_nonneg hl) (c109_le_of_sub_nonneg hr)
    have ht (x y : F) : (x+y)+(x+ -y) = (𝟙+𝟙)*x := by
        rw [add_add_add_comm,add_neg_cancel,add_zero,right_distrib,one_mul]
    have hn := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
    rw [zero_add] at hn
    have he : a = b := TreeR.mul_left_cancel_of_apart (Or.inr (TreeR.lt_trans TreeR.zero_lt_one hn))
        (by rw [← ht a p,← ht b q,hp,hm])
    rw [he] at hp
    exact ⟨he,add_left_cancel hp⟩

theorem no_one_sided {x y u v : Mode} (h : Match x y u v) (hx : valid x) (hy : valid y)
        (hu : valid u) (hv : valid v) (hi : future (energy x y) (momentum x y))
        (ho : future (energy u v) (momentum u v))
        (hn : ¬ (energy x y = energy u v ∧ momentum x y = momentum u v)) :
        ¬ causal (energy x y+ -energy u v) (momentum x y+ -momentum u v) ∧
        ¬ causal (energy u v+ -energy x y) (momentum u v+ -momentum x y) := by
    have he := total_product h hx hy hu hv
    refine ⟨fun hc => hn (causal_equal he hi ho hc),?_⟩
    intro hc
    obtain ⟨h1,h2⟩ := causal_equal he.symm ho hi hc
    exact hn ⟨h1.symm,h2.symm⟩

theorem transfer_limit {b r c t h : F} (hb : causal b r) (hc : causal c t)
        (hh : t+ -r = h) : h ≤ b+c ∧ -h ≤ b+c := by
    have hl := c109_add_nonneg hb.1 hc.2
    have hr := c109_add_nonneg hb.2 hc.1
    rw [add_add_add_comm,add_comm r (-t)] at hl
    rw [add_add_add_comm,add_comm (-r) t,hh] at hr
    constructor
    · apply c109_le_of_sub_nonneg
      rw [← hh,neg_add,neg_neg]
      exact hl
    · apply c109_le_of_sub_nonneg
      rw [neg_neg]
      exact hr

theorem cost {b c d x : F} (hd : c+ -b = d) (hx : x ≤ b+c) :
        x+ -d ≤ b+b ∧ x+d ≤ c+c := by
    have hl := TreeR.add_le_add_right (-d) hx
    have hr := TreeR.add_le_add_right d hx
    have h1 : b+c+ -d = b+b := by
        rw [← hd,neg_add,neg_neg,← add_assoc,add_assoc b c (-c),add_neg_cancel,add_zero]
    have h2 : b+c+d = c+c := by
        rw [← hd,add_add_add_comm,add_comm c (-b),← add_assoc,add_assoc b c (-b),
            add_comm c (-b),← add_assoc,add_neg_cancel,zero_add]
    rw [h1] at hl
    rw [h2] at hr
    exact ⟨hl,hr⟩

theorem lower_bounds {b r c t d h : F} (hb : causal b r) (hc : causal c t)
        (hd : c+ -b = d) (hh : t+ -r = h) :
        (h+ -d ≤ b+b ∧ h+d ≤ c+c) ∧ (-h+ -d ≤ b+b ∧ -h+d ≤ c+c) := by
    have he := transfer_limit hb hc hh
    exact ⟨cost hd he.1,cost hd he.2⟩

theorem causal_ray {b : F} (hb : 𝟘 ≤ b) : causal b b ∧ causal b (-b) := by
    have hh := c109_add_nonneg hb hb
    unfold causal
    rw [add_neg_cancel,neg_neg]
    exact ⟨⟨hh,TreeR.le_refl _⟩,TreeR.le_refl _,hh⟩

theorem sharp_cost {b c d x : F} (hd : c+ -b = d) (hx : x = c+b) :
        x+ -d = b+b ∧ x+d = c+c := by
    rw [hx,← hd,neg_add,neg_neg,add_add_add_comm c b (-c),add_neg_cancel,zero_add,
        add_add_add_comm,add_neg_cancel,add_zero]
    exact ⟨rfl,rfl⟩

theorem saturated_rays {b c d : F} (hb : 𝟘 ≤ b) (hc : 𝟘 ≤ c) (hd : c+ -b = d) :
        (causal b (-b) ∧ causal c c ∧
            (c+ -(-b))+ -d = b+b ∧ (c+ -(-b))+d = c+c) ∧
        (causal b b ∧ causal c (-c) ∧
            -(-c+ -b)+ -d = b+b ∧ -(-c+ -b)+d = c+c) := by
    rw [neg_neg,neg_add,neg_neg,neg_neg]
    exact ⟨⟨(causal_ray hb).2,(causal_ray hc).1,sharp_cost hd rfl⟩,
        (causal_ray hb).1,(causal_ray hc).2,sharp_cost hd rfl⟩

end CNNA.BalanceCone
