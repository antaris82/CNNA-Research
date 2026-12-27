import Phase3_0270.ActualBorn
import Phase3_0270.BornWeak

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFOutletLimit CNNA.PaperEActual CNNA.JointStep CNNA.JointReduction
open CNNA.BornTerminal (Graph)
open CNNA.BornBoth (residual)
open CNNA.BornLimit CNNA.BornEffect
namespace CNNA.PaperEProbe

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "H" => c109Half

def polar (p : N) (x w : V p) : F := (E p (A p x w) + -(E p x + E p w))*H

theorem polar_eq (p : N) (x w : V p) : polar p x w = B p x w :=
  (CNNA.BornBoth.polar p x w).symm

def tail (p : N) (y : TreeN → V p) (j : TreeN) :=
  residual p SixArm.six (r248Arity j) (y j)

def finiteTail (p : N) (n : TreeN → TreeN) (d : Bool) (j : TreeN) :=
  residual p SixArm.six (r248Arity j)
    (effect p SixArm.six j (rotor j) d (r248Arity j+n j) (source p))

def cal (p : N) (n : TreeN → TreeN) (j : TreeN) := finiteTail p n false j

def Adequate (p : N) (n : TreeN → TreeN) : Prop :=
  ∀ j d y, Graph p SixArm.six j (rotor j) d (source p) y →
    E p (D p (finiteTail p n d j) (residual p SixArm.six (r248Arity j) y)) ≤ ofQ (eps j)

theorem uniform_schedule (p : N) :
    ∃ n : TreeN → TreeN, LongWindow n ∧
      ∀ m : TreeN → TreeN, (∀ j, TreeN.PathLE (n j) (m j)) → Adequate p m := by
  obtain ⟨n,hn⟩ := CNNA.BornStrong.diagonal p (source p) cubicWindow
  refine ⟨n,?_,?_⟩
  · intro k
    obtain ⟨r,hr⟩ := cubic_long_window k
    exact ⟨r,fun i hi => TOField.le_trans (hr i hi) (TOField.natCast_le (hn i).1)⟩
  intro m hm j d y hy
  have ht : TreeN.PathLE (m j) (r248Arity j+m j) := by
    rw [TreeN.add_comm]
    exact TreeN.le_add _ _
  exact TreeR.le_trans (CNNA.BornWindow.residual_contract p SixArm.six (r248Arity j) _ _)
    ((hn j).2 _ (TreeN.le_trans (hm j) ht) SixArm.six (rotor j) (rotor_unit j) d y hy)

theorem schedule (p : N) : ∃ n : TreeN → TreeN, LongWindow n ∧ Adequate p n := by
  obtain ⟨n,hn,h⟩ := uniform_schedule p
  exact ⟨n,hn,h n (fun j => TreeN.le_refl (n j))⟩

theorem small_error (p : N) (n : TreeN → TreeN) (hn : Adequate p n)
    (d : Bool) (y : TreeN → V p)
    (hy : ∀ j, Graph p SixArm.six j (rotor j) d (source p) (y j)) :
    ConvergesTo (fun j => E p (D p (finiteTail p n d j) (tail p y j))) 𝟘 := by
  apply small (fun _ => omegaHaarCompletion_energy_nonneg _ _)
  intro k
  exact ⟨k,fun j hj => TreeR.le_trans (hn j d _ (hy j)) (ofQ_le_ofQ (eps_le_eps hj))⟩

theorem move_reference (p : N) (x y z : TreeN → V p) {a b : F}
    (hd : ConvergesTo (fun j => E p (D p (x j) (y j))) 𝟘)
    (hz : ConvergesTo (fun j => E p (z j)) a)
    (h : ConvergesTo (fun j => B p (y j) (z j)) b) :
    ConvergesTo (fun j => B p (x j) (z j)) b := by
  have hh := TreeR.converges_add (CNNA.BornWeak.pair_zero p _ _ hd hz) h
  rw [zero_add] at hh
  apply change_limit hh
  intro j
  rw [omegaHaarCompletion_pair_difference_left,add_assoc,neg_add_cancel,add_zero]

theorem calibrated (p : N) (n : TreeN → TreeN) (hn : Adequate p n)
    (y z : TreeN → V p)
    (hy : ∀ j, Graph p SixArm.six j (rotor j) false (source p) (y j))
    (hr : response p (tail p y) (tail p z) (H*H)) :
    ConvergesTo (fun j => polar p (cal p n j) (tail p y j)) (H*H) ∧
    ConvergesTo (fun j => polar p (cal p n j) (tail p z j)) (-(H*H)) := by
  have ht := small_error p n hn false y hy
  have hu : ConvergesTo (fun j => B p (tail p y j) (tail p y j)) (H*H) := by
    simp only [omegaHaarCompletion_pair_self]
    exact hr.1
  simp only [polar_eq]
  exact ⟨move_reference p _ _ _ ht hr.1 hu,move_reference p _ _ _ ht hr.2.1 hr.2.2.1⟩

theorem launch (p : N) :
    ∃ n : TreeN → TreeN, ∃ y z : TreeN → V p, LongWindow n ∧
      (∀ j, Graph p SixArm.six j (rotor j) false (source p) (y j)) ∧
      (∀ j, Graph p SixArm.six j (rotor j) true (source p) (z j)) ∧
      response p (tail p y) (tail p z) (H*H) ∧
      ConvergesTo (fun j => polar p (cal p n j) (tail p y j)) (H*H) ∧
      ConvergesTo (fun j => polar p (cal p n j) (tail p z j)) (-(H*H)) := by
  obtain ⟨n,hn,hq⟩ := schedule p
  obtain ⟨y,z,hy,hz,_,hr⟩ := (quarter p).2.2.2
  exact ⟨n,y,z,hn,hy,hz,hr,calibrated p n hq y z hy hr⟩

end CNNA.PaperEProbe
