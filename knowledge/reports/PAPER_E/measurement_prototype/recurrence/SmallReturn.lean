import StrictFirst

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open LocalStar.Rootless.PortBridge CNNA.PaperEPrototype.ReturnStep
namespace CNNA.PaperEEmpty

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "F" => TreeR QStar
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "H" => c109Half

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private def size : List TreeN → TreeN
  | [] => o
  | _::xs => s (size xs)

private def distinct : List TreeN → Prop
  | [] => True
  | i::xs => (∀ j ∈ xs, Lt j i) ∧ distinct xs

private theorem many (n : TreeN) :
    ∃ xs : List TreeN, size xs = n ∧ distinct xs ∧ ∀ j ∈ xs, Lt j n := by
  induction n with
  | nil => exact ⟨[],rfl,trivial,fun _ h => by cases h⟩
  | cons d n ih =>
    cases d
    obtain ⟨xs,he,hd,hl⟩ := ih
    refine ⟨n::xs,congrArg s he,⟨hl,hd⟩,fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with h|h
    · rw [h]; exact TreeN.lt_succ_self _
    · exact TreeN.lt_of_lt_of_le (hl j h) (TreeN.le_succ n)

private def Part (P : TreeN → Prop) (xs ys : List TreeN) :=
  distinct ys ∧ ∀ i ∈ ys, i ∈ xs ∧ P i

private theorem pieces (P Q : TreeN → Prop) (xs : List TreeN)
    (hd : distinct xs) (hc : ∀ i ∈ xs, P i ∨ Q i) :
    ∃ ys zs, Part P xs ys ∧ Part Q xs zs ∧ size xs = size ys + size zs := by
  induction xs with
  | nil =>
    have h : ∀ R, Part R [] [] := fun _ => ⟨trivial,fun _ h => by cases h⟩
    exact ⟨[],[],h P,h Q,rfl⟩
  | cons i xs ih =>
    obtain ⟨ys,zs,hy,hz,he⟩ := ih hd.2 (fun j hj => hc j (List.mem_cons_of_mem _ hj))
    have skip {R : TreeN → Prop} {ns} (hr : Part R xs ns) : Part R (i::xs) ns :=
      ⟨hr.1,fun j hj => ⟨List.mem_cons_of_mem _ (hr.2 j hj).1,(hr.2 j hj).2⟩⟩
    have take {R : TreeN → Prop} {ns} (hr : Part R xs ns) (hi : R i) :
        Part R (i::xs) (i::ns) := by
      refine ⟨⟨fun j hj => hd.1 j (hr.2 j hj).1,hr.1⟩,fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with h|h
      · rw [h]; exact ⟨List.mem_cons_self,hi⟩
      · exact (skip hr).2 j h
    rcases hc i List.mem_cons_self with h|h
    · refine ⟨i::ys,zs,take hy h,skip hz,?_⟩
      rw [size,size,he,TreeN.succ_add]
    · refine ⟨ys,i::zs,skip hy,take hz h,?_⟩
      rw [size,size,he,TreeN.add_succ]

private def Close (xs : List TreeN) (f : TreeN → F) (e : F) :=
  ∀ i ∈ xs, ∀ j ∈ xs, Tiny (f i + -f j) e

private theorem narrow {xs : List TreeN} {f : TreeN → F} {a r : F}
    (h : ∀ i ∈ xs, a ≤ f i ∧ f i ≤ a+(r+r)) :
    Close xs f (r+r) := by
  have hh (i : TreeN) (hi : i ∈ xs) (j : TreeN) (hj : j ∈ xs) :
      f i + -f j ≤ r+r := by
    have v := TreeR.add_le_add (h i hi).2 (flip (h j hj).1)
    rwa [add_right_comm a,add_neg_cancel,zero_add] at v
  intro i hi j hj
  have hl := flip (hh j hj i hi)
  rw [neg_add (f j),neg_neg,add_comm (-(f j))] at hl
  exact ⟨hl,hh i hi j hj⟩

private theorem strip (R : Prop) (f : TreeN → F) (r : F) (hr : 𝟘 < r) (a : F)
    (n b : TreeN) (xs : List TreeN) (hd : distinct xs)
    (hx : ∀ i ∈ xs, a ≤ f i ∧ f i ≤ a+num n*r+r)
    (hs : ∀ ys : List TreeN, distinct ys → (∀ i ∈ ys, i ∈ xs) →
      Close ys f (r+r) → R ∨ L (size ys) b) :
    R ∨ L (size xs) (s n*b) := by
  induction n generalizing xs with
  | nil =>
    have hc : Close xs f (r+r) := by
      apply narrow (a:=a)
      intro i hi
      have hh := hx i hi
      change a ≤ f i ∧ f i ≤ a+𝟘*r+r at hh
      rw [zero_mul,add_zero] at hh
      have hl := TreeR.add_le_add_right r (TreeR.le_of_lt hr)
      rw [zero_add] at hl
      exact ⟨hh.1,TreeR.le_trans hh.2 (TreeR.add_le_add_left _ hl)⟩
    rw [show ([] : TreeN) = o from rfl,TreeN.succ_mul,TreeN.zero_mul,TreeN.add_zero]
    exact hs xs hd (fun _ h => h) hc
  | cons d n ih =>
    cases d
    let x := a+num n*r
    have hh := TreeR.add_lt_add_right x hr
    rw [zero_add,add_comm r] at hh
    obtain ⟨ys,zs,hy,hz,he⟩ := pieces (fun i => x < f i) (fun i => f i < x+r) xs hd
      (fun i _ => TreeR.lt_cotrans (f i) hh)
    have hcy : Close ys f (r+r) := by
      apply narrow (a:=x)
      intro i hi
      have ht := (hx i (hy.2 i hi).1).2
      change f i ≤ a+num (s n)*r+r at ht
      rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul,← add_assoc] at ht
      rw [← add_assoc]
      exact ⟨TreeR.le_of_lt (hy.2 i hi).2,ht⟩
    rcases hs ys hy.1 (fun i hi => (hy.2 i hi).1) hcy with h|h
    · exact .inl h
    have sub (i : TreeN) (hi : i ∈ zs) : i ∈ xs := (hz.2 i hi).1
    rcases ih zs hz.1 (fun i hi => ⟨(hx i (sub i hi)).1,TreeR.le_of_lt (hz.2 i hi).2⟩)
      (fun ws hw he' => hs ws hw (fun i hi => sub i (he' i hi))) with v|v
    · exact .inl v
    refine .inr ?_
    change L (size xs) (s (s n)*b)
    rw [he,TreeN.succ_mul (s n)]
    exact TreeN.le_trans (TreeN.add_le_add_right _ h) (TreeN.add_le_add_left _ v)

private theorem collide (r : F) (xs : List TreeN) (hd : distinct xs)
    (hx : Close xs (fun j => (z j).1) (r+r)) (hy : Close xs (fun j => (z j).2) (r+r)) :
    (∃ p, Lt o p ∧ Near p ((r+r)+(r+r))) ∨ L (size xs) u := by
  rcases xs with _|⟨j,_|⟨i,xs⟩⟩
  · exact .inr (TreeN.zero_le _)
  · exact .inr (TreeN.le_refl _)
  have he := hd.1 i List.mem_cons_self
  have ha := hx j List.mem_cons_self i (List.mem_cons_of_mem _ List.mem_cons_self)
  have hb := hy j List.mem_cons_self i (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨k,hk⟩ := TreeN.exists_of_lt he
  rw [hk] at ha hb
  exact .inl ⟨s k,TreeN.zero_lt_succ _,near_of_gap i (s k) (r+r) ha hb⟩

private theorem grid (r : F) (hr : 𝟘 < r) :
    ∃ p, Lt o p ∧ Near p ((r+r)+(r+r)) := by
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr hr : RApart r 𝟘)
  obtain ⟨n,hn⟩ := TreeR.archimedean (d*(𝟙+𝟙))
  have hs := TreeR.mul_lt_mul_of_pos_left hr hn
  rw [← mul_assoc,hd,one_mul,mul_comm r] at hs
  have ht := TreeR.add_le_add_left (-𝟙) (TreeR.le_of_lt hs)
  rw [← add_assoc,neg_add_cancel,zero_add] at ht
  have hu := TreeR.add_le_add_left (-𝟙+num n*r) (TreeR.le_of_lt hr)
  rw [add_zero] at hu
  have h (x : F) (hx : Tiny x 𝟙) : -𝟙 ≤ x ∧ x ≤ -𝟙+num n*r+r :=
    ⟨hx.1,TreeR.le_trans hx.2 (TreeR.le_trans ht hu)⟩
  let R := ∃ p, Lt o p ∧ Near p ((r+r)+(r+r))
  let m := s n*(s n*u)
  obtain ⟨xs,he,hx,_⟩ := many (s m)
  have hr' : R ∨ L (size xs) m := by
    refine strip R (fun j => (z j).1) r hr (-𝟙) n (s n*u) xs hx
      (fun i _ => h _ (z_tiny i).1) ?_
    intro ys hy _ h₁
    refine strip R (fun j => (z j).2) r hr (-𝟙) n u ys hy
      (fun i _ => h _ (z_tiny i).2) ?_
    intro zs hz hsub h₂
    exact collide r zs hz (fun i hi j hj => h₁ i (hsub i hi) j (hsub j hj)) h₂
  rw [he] at hr'
  exact hr'.resolve_right (fun v => TreeN.not_lt_of_le v (TreeN.lt_succ_self m))

theorem small_return (e : F) (he : 𝟘 < e) :
    ∃ p, Lt o p ∧ Near p e := by
  have h := grid (H*(H*e)) (TreeR.mul_pos c109_half_pos (TreeR.mul_pos c109_half_pos he))
  rwa [half_split,half_split] at h

end CNNA.PaperEEmpty
