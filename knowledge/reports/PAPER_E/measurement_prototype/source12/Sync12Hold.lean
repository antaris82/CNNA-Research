import Sync12Weight

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
namespace CNNA.PaperESync

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "I" => omegaHaarCompletion_responseIterate
local notation "P" => omegaHaarCompletion_pair

variable (p : N) (h : TreeN → Bool)

def prior : TreeN → TreeN
  | [] => o
  | _::t => if h t then s (prior t) else prior t

def drive (x : V p) : TreeN → V p
  | [] => x
  | _::t => if h t then omegaHaarCompletion_responseStep p A B (drive x t) else drive x t

def source (q : C) := port p q.1 q.2
def reading (q : C) (t : TreeN) := extract p (drive p h (source p q) t)
def raw (q : C) (t : TreeN) := extract p (I p A B t (source p q))

theorem driven (x : V p) (t : TreeN) :
    drive p h x t = I p A B (prior h t) x := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    cases c
    rw [drive,prior,ih]
    cases he : h t <;> rfl

theorem preserves (x y : V p) (t : TreeN) :
    P p (drive p h x t) (drive p h y t) = P p x y := by
  rw [driven,driven,omegaHaarCompletion_responseIterate_pair]

theorem raw_port (q : C) (t : TreeN) :
    raw p q t = turn q t := by
  rw [raw,source,free,extract_port]

theorem read_port (q : C) (t : TreeN) :
    reading p h q t = turn q (prior h t) := by
  rw [reading,driven,← raw,raw_port]

def balance (q : C) (a : Bool) : TreeN → F
  | [] => 𝟘
  | _::t => if h t then balance q a t + deposit a (reading p h q t) else balance q a t

theorem compressed (q : C) (a : Bool) (t : TreeN) :
    balance p h q a t = acc a q (prior h t) := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    cases c
    rw [balance,prior,ih,read_port]
    cases he : h t <;> rfl

theorem compressed_ideal (a : Bool) (t : TreeN) :
    balance p h ideal a t = eval (weightPrefix (feed a) (prior h t)) := by
  rw [compressed,ideal_history]

def waiting : TreeN → TreeN
  | [] => o
  | _::t => if h t then waiting t else s (waiting t)

theorem prior_succ (t : TreeN) :
    prior h (s t) = if h t then s (prior h t) else prior h t := rfl

theorem waiting_succ (t : TreeN) :
    waiting h (s t) = if h t then waiting h t else s (waiting h t) := rfl

theorem split (t : TreeN) : prior h t + waiting h t = t := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    cases c
    change prior h (s t) + waiting h (s t) = s t
    rw [prior_succ,waiting_succ]
    cases he : h t
    · change prior h t + s (waiting h t) = s t
      rw [TreeN.add_succ,ih]
    · change s (prior h t) + waiting h t = s t
      rw [TreeN.succ_add,ih]

theorem free_agrees (a : Bool) (t : TreeN) :
    deposit a (raw p ideal t) = deposit a (reading p h ideal t) ↔ waiting h t = o := by
  rw [raw_port,read_port,weight_clock]
  constructor
  · intro ht
    apply TreeN.add_left_cancel (k:=prior h t)
    rw [TreeN.add_zero,split]
    exact ht
  · intro ht
    have e := split h t
    rwa [ht,TreeN.add_zero,eq_comm] at e

theorem no_resync (a : Bool) (i j : TreeN) (hi : h i = false) :
    deposit a (raw p ideal (j + s i)) ≠ deposit a (reading p h ideal (j + s i)) := by
  have ng : waiting h (j+s i) ≠ o := by
    induction j with
    | nil =>
      change waiting h (s i) ≠ o
      rw [waiting_succ,hi]
      intro hh
      cases hh
    | cons c j ih =>
      cases c
      rw [TreeN.cons_add,waiting]
      cases he : h (j+s i)
      · intro hh
        cases hh
      · exact ih
  exact fun e => ng ((free_agrees p h a (j+s i)).mp e)

theorem prescribed (q : C) (t k : TreeN) (ht : prior h t = k) :
    reading p h q t = turn q k ∧
    ∀ a, balance p h q a t = acc a q k := by
  rw [read_port,ht]
  exact ⟨rfl,fun a => by rw [compressed,ht]⟩

theorem necessary (a : Bool) (t k : TreeN) :
    deposit a (reading p h ideal t) = deposit a (turn ideal k) ↔ prior h t = k := by
  rw [read_port,weight_clock]

theorem free_after (a : Bool) (n i j : TreeN) :
    deposit a (raw p (turn ideal n) i) = deposit a (raw p (turn ideal n) j) ↔ i=j := by
  have aux (k : TreeN) : raw p (turn ideal n) k = turn ideal (k+n) := by
    rw [raw_port,turn,turn,turn,orbit_add,r173Rotation_mul_assoc]
  rw [aux,aux,weight_clock]
  exact ⟨TreeN.add_right_cancel,fun e => by rw [e]⟩

theorem step_iff (a : Bool) (t k : TreeN) :
    deposit a (raw p ideal t) = deposit a (raw p (turn ideal k) u) ↔ t=s k := by
  have h1 : raw p (turn ideal k) u = turn ideal (s k) := by
    rw [raw_port,turn,turn,turn,show s k = u+k from rfl,orbit_add,r173Rotation_mul_assoc]
  rw [h1,raw_port,weight_clock]

end CNNA.PaperESync
