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

-- Evaluation rules of Aexp
namespace Aexp
  def eval (e : Aexp) (st : State) : Number :=
    match e with
    | num n => n
    | loc l => st l
    | add a₀ a₁ => eval a₀ st + eval a₁ st
    | minus a₀ a₁ => eval a₀ st - eval a₁ st
    | mult a₀ a₁ => eval a₀ st * eval a₁ st

  axiom a₀_equiv_a₁ (a₀ a₁ : Aexp) :
  ∀ n : Number, ∀ σ : State, eval a₀ σ = n ↔ eval a₁ σ = n
end Aexp

-- Evaluation rules of Bexp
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

  axiom b₀_equiv_b₁ (b₀ b₁ : Bexp) :
  ∀ t : Bool, ∀ σ : State, eval b₀ σ = t ↔ eval a₁ σ = t
end Bexp

-- Execution rules of Com
namespace Com
  partial def exec (c : Com) (st : State) : State :=
  match c with
  | skip => st
  | assign l a =>
    let m := Aexp.eval a st
    fun l => m
  | seq c₀ c₁ =>
    let st'' := exec c₀ st
    let st' := exec c₁ st''
    st'
  | ite b c₀ c₁ =>
    match Bexp.eval b st with
    | true => exec c₀ st
    | false => exec c₁ st
  | .while b c =>
    match Bexp.eval b st with
    | true =>
      let st'' := exec c st
      let st' := exec (.while b c) st''
      st'
    | false => st

axiom c₀_equiv_c₁ (c₀ c₁ : Com) :
  ∀ σ : State, ∀ σ' : State, exec c₀ σ = σ' ↔ exec c₁ σ = σ'

theorem simple_proof_2_5 (b : Bexp) (c : Com) :
  let w := (WHILE b DO c END)
  let c_if := (IF b THEN c ;; w ELSE skip END)
  ∀ σ : State, ∀ σ' : State, exec w σ = σ' ↔ exec c_if σ = σ' := sorry
end Com

end IMP
