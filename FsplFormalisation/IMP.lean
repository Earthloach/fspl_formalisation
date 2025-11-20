-- IMP language formalisation
namespace IMP

abbrev Loc := String
abbrev Number := Int

inductive Aexp where
  | num (n : Number) : Aexp
  | loc (l : Loc) : Aexp
  | add (a₀ a₁ : Aexp) : Aexp
  | minus (a₀ a₁ : Aexp) : Aexp
  | mult (a₀ a₁ : Aexp) : Aexp
  deriving Repr

inductive Bexp where
  | true  : Bexp
  | false : Bexp
  | eq (a₀ a₁ : Aexp) : Bexp
  | le (a₀ a₁ : Aexp) : Bexp
  | not (b : Bexp) : Bexp
  | and (b₀ b₁ : Bexp) : Bexp
  | or (b₀ b₁ : Bexp) : Bexp
  deriving Repr

inductive Com where
  | skip : Com
  | assign (l : Loc) (a : Aexp) : Com
  | seq (c₀ c₁ : Com) : Com
  | ite (b : Bexp) (c₀ c₁ : Com) : Com
  | while (b : Bexp) (c : Com) : Com
  deriving Repr

-- State function
def State := Loc → Number

-- Syntactic sugars (notations) for IMP
-- Aexp operations
prefix:max "$" => Aexp.num
infixl:65 " + " => Aexp.add
infixl:65 " - " => Aexp.minus
infixl:70 " * " => Aexp.mult

-- Bexp operations
prefix:75 "¬" => Bexp.not
infixl:30 " ∨ " => Bexp.or
infixl:35 " ∧ " => Bexp.and
infix:50 " == " => Bexp.eq
infix:50 " ≤ " => Bexp.le

-- Com operations
notation:60 l " ::= " a => Com.assign l a
infixr:10 " ;; " => Com.seq
notation:5 "IF" b "THEN" c₀ "ELSE" c₁ "END" => Com.ite b c₀ c₁
notation:5 "WHILE" b "DO" c "END" => Com.while b c

-- Evaluation of Aexp
namespace Aexp
  def eval (e : Aexp) (st : State) : Number :=
    match e with
    | num n => n
    | loc l => st l
    | add a₀ a₁ => eval a₀ st + eval a₁ st
    | minus a₀ a₁ => eval a₀ st - eval a₁ st
    | mult a₀ a₁ => eval a₀ st * eval a₁ st

  def equiv (a₀ a₁ : Aexp) : Prop :=
  ∀ n σ, eval a₀ σ = n ↔ eval a₁ σ = n
end Aexp

-- Evaluation of Bexp
namespace Bexp
  def eval (e : Bexp) (st : State) : Bool :=
    match e with
    | true => Bool.true
    | false => Bool.false
    | eq a₀ a₁ => Aexp.eval a₀ st == Aexp.eval a₁ st
    | le a₀ a₁ => Aexp.eval a₀ st <= Aexp.eval a₁ st
    | not b => !(eval b st)
    | and b₀ b₁ => (eval b₀ st) && (eval b₁ st)
    | or b₀ b₁ => (eval b₀ st) || (eval b₁ st)

  def equiv (b₀ b₁ : Bexp) : Prop :=
  ∀ t σ, eval b₀ σ = t ↔ eval b₁ σ = t
end Bexp

namespace Com
  def update (st : State) (l : Loc) (n : Number) : State :=
    fun l' => if l' = l then n else st l'

  -- Execution rules of Com (Big step semantics)
  inductive Exec : Com → State → State → Prop where
  | skip {σ : State} :
      Exec Com.skip σ σ
  | assign {l : Loc} {a : Aexp} {σ : State} :
      Exec (Com.assign l a) σ (update σ l (Aexp.eval a σ))
  | seq {c₀ c₁ : Com} {σ σ' σ'' : State} :
      Exec c₀ σ σ' →
      Exec c₁ σ' σ'' →
      Exec (Com.seq c₀ c₁) σ σ''
  | ite_true {b : Bexp} {c₀ c₁ : Com} {σ σ' : State} :
      Bexp.eval b σ = true →
      Exec c₀ σ σ' →
      Exec (Com.ite b c₀ c₁) σ σ'
  | ite_false {b : Bexp} {c₀ c₁ : Com} {σ σ' : State} :
      Bexp.eval b σ = false →
      Exec c₁ σ σ' →
      Exec (Com.ite b c₀ c₁) σ σ'
  | while_false {b : Bexp} {c : Com} {σ : State} :
      Bexp.eval b σ = false →
      Exec (Com.while b c) σ σ
  | while_true {b : Bexp} {c : Com} {σ σ' σ'' : State} :
      Bexp.eval b σ = true →
      Exec c σ σ' →
      Exec (Com.while b c) σ' σ'' →
      Exec (Com.while b c) σ σ''

def equiv (c₀ c₁ : Com) : Prop :=
  ∀ σ σ', Exec c₀ σ σ' ↔ Exec c₁ σ σ'

-- Simple term proof 2.5 from chapter 2
theorem simple_proof_2_5 (b : Bexp) (c : Com) (σ σ' : State) :
  Exec (WHILE b DO c END) σ σ' ↔
  Exec (IF b THEN c ;; (WHILE b DO c END) ELSE skip END) σ σ' :=
  ⟨fun h => match h with
    | .while_false hb => Exec.ite_false hb Exec.skip
    | .while_true hb hc hw => Exec.ite_true hb (Exec.seq hc hw),
   fun h => match h with
    | .ite_false hb .skip => Exec.while_false hb
    | .ite_true hb (.seq hc hw) => Exec.while_true hb hc hw⟩

end Com

end IMP
