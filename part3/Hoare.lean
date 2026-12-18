inductive Expression : Type where
| var   : String      -> Expression
| val   : Nat         -> Expression
| plus  : Expression  -> Expression -> Expression
| minus : Expression  -> Expression -> Expression
| mult  : Expression  -> Expression -> Expression

def interpret_expression (f : String -> Nat)(e : Expression) :=
match e with
| Expression.var i       => (f i)
| Expression.val i       => i
| Expression.plus e0 e1  => (interpret_expression f e0) + (interpret_expression f e1)
| Expression.minus e0 e1 => (interpret_expression f e0) - (interpret_expression f e1)
| Expression.mult e0 e1  => (interpret_expression f e0) * (interpret_expression f e1)

inductive Predicate : Type where
| true      : Predicate
| eq        : Expression -> Expression -> Predicate
| le        : Expression -> Expression -> Predicate
| not       : Predicate  -> Predicate
| and       : Predicate  -> Predicate -> Predicate
| or        : Predicate  -> Predicate -> Predicate
| implies   : Predicate  -> Predicate -> Predicate

def interpret_predicate (f : String -> Nat)(p : Predicate) :=
match p with
| Predicate.true                => true
| Predicate.eq exp0 exp1        => (interpret_expression f exp0) = (interpret_expression f exp1)
| Predicate.le exp0 exp1        => (interpret_expression f exp0) ≤ (interpret_expression f exp1)
| Predicate.not pred0           => ¬(interpret_predicate f pred0)
| Predicate.and pred0 pred1     => (interpret_predicate f pred0) ∧ (interpret_predicate f pred1)
| Predicate.or pred0 pred1      => (interpret_predicate f pred0) ∨ (interpret_predicate f pred1)
| Predicate.implies pred0 pred1 => (interpret_predicate f pred0) → (interpret_predicate f pred1)

inductive is_true (p : Predicate) : Prop where
| d : (forall (f : String->Nat), (interpret_predicate f p)) -> is_true p

inductive Program : Type where
| affectation : String    -> Expression -> Program
| sequence    : Program   -> Program    -> Program
| if          : Predicate -> Program    -> Program -> Program
| while       : Predicate -> Program    -> Program

def substitute_in_expression (e0 : Expression)(i : String)(e1 : Expression) : Expression :=
match e0 with
| Expression.var j        => if ( i = j) then e1 else e0
| Expression.val _        => e0
| Expression.plus el er   => Expression.plus  (substitute_in_expression el i e1) (substitute_in_expression er i e1)
| Expression.minus el er  => Expression.minus (substitute_in_expression el i e1) (substitute_in_expression er i e1)
| Expression.mult el er   => Expression.mult  (substitute_in_expression el i e1) (substitute_in_expression er i e1)

def substitute_in_predicate (p0 : Predicate)(i : String)(e1 : Expression) : Predicate :=
match p0 with
| Predicate.true          => Predicate.true
| Predicate.eq el er      => Predicate.eq       (substitute_in_expression el i e1)  (substitute_in_expression er i e1)
| Predicate.le el er      => Predicate.le       (substitute_in_expression el i e1)  (substitute_in_expression er i e1)
| Predicate.not p0        => Predicate.not      (substitute_in_predicate p0 i e1)
| Predicate.and p0 p1     => Predicate.and      (substitute_in_predicate p0 i e1)   (substitute_in_predicate p1 i e1)
| Predicate.or p0 p1      => Predicate.or       (substitute_in_predicate p0 i e1)   (substitute_in_predicate p1 i e1)
| Predicate.implies p0 p1 => Predicate.implies  (substitute_in_predicate p0 i e1)   (substitute_in_predicate p1 i e1)

inductive Hoare : Predicate -> Program -> Predicate -> Prop where
| affectation   : ∀ P i e,        Hoare (substitute_in_predicate P i e) (Program.affectation i e) P
| sequence      : ∀ P Q R C0 C1,  Hoare P C0 Q → Hoare Q C1 R       → Hoare P (Program.sequence C0 C1) R
| while         : ∀ P B S,        Hoare (Predicate.and P B) S P     → Hoare P (Program.while B S) (Predicate.and (Predicate.not B) P)
| if            : ∀ P Q S T B,    Hoare (Predicate.and P B) S Q     → Hoare (Predicate.and P (Predicate.not B)) T Q → Hoare P (Program.if B S T) Q
| weakning      : ∀ P Q R C,      is_true (Predicate.implies P  R)  → Hoare R C Q                                   → Hoare P C Q

def P0 := Predicate.true
def P1 := Predicate.eq (Expression.var "A") (Expression.plus (Expression.mult (Expression.val 0) (Expression.var "B")) (Expression.var "R"))
def P2 := Predicate.eq (Expression.var "A") (Expression.plus (Expression.mult (Expression.val 0) (Expression.var "B")) (Expression.var "A"))
def P3 := Predicate.eq (Expression.var "A") (Expression.plus (Expression.mult (Expression.var "D") (Expression.var "B")) (Expression.var "R"))
def Prog0 := Program.sequence (Program.affectation "R" (Expression.var "A")) (Program.affectation "D" (Expression.val 0))

theorem tmp0 : Hoare P0 Prog0 P3 := by
  apply (Hoare.sequence P0 P1)
  · apply Hoare.weakning P0 P1 P2
    apply is_true.d
    intros f
    unfold P0 P2
    unfold interpret_predicate
    unfold interpret_predicate
    unfold interpret_expression
    unfold interpret_expression
    unfold interpret_expression
    rw [Nat.mul_comm]; rw[Nat.mul_zero]; rw [Nat.add_comm];rw [Nat.add_zero]
    simp
    apply (Hoare.affectation P1 "R")
  · apply (Hoare.affectation P3 "D")

def P4 := Predicate.eq (Expression.var "A") (Expression.plus (Expression.mult (Expression.var "D") (Expression.var "B")) (Expression.minus (Expression.var "R") (Expression.var "B")))
def P5 := Predicate.and P3 (Predicate.le (Expression.var "B") (Expression.var "R"))
def P6 := Predicate.eq (Expression.var "A") (Expression.plus (Expression.mult (Expression.plus (Expression.var "D") (Expression.val 1)) (Expression.var "B")) (Expression.minus (Expression.var "R") (Expression.var "B")))
def Prog1 := Program.sequence (Program.affectation "D" (Expression.plus (Expression.var "D") (Expression.val 1))) (Program.affectation "R" (Expression.minus (Expression.var "R") (Expression.var "B")))

theorem tmp1 : Hoare P5 Prog1 P3 := by
  apply Hoare.sequence P5 P4
  · apply Hoare.weakning P5 P4 P6
    apply is_true.d
    intros f
    unfold P5 P6 P3
    unfold interpret_predicate
    unfold interpret_predicate
    unfold interpret_predicate
    unfold interpret_expression
    unfold interpret_expression
    unfold interpret_expression
    unfold interpret_expression
    rw [decide_eq_true_eq]
    rw [decide_eq_true_eq]
    rw [decide_eq_true_eq]
    rw [decide_eq_true_eq]
    rw [decide_eq_true_eq]
    intros H
    rw [Nat.mul_comm] ; rw [Nat.mul_add]; rw [Nat.mul_one]
    rw [Nat.add_comm];
    rw [Nat.add_comm ((f "B") * (f "D")) (f "B")]
    rw [<- Nat.add_assoc]
    rw [Nat.sub_add_cancel]; rw [Nat.add_comm]; rw [Nat.mul_comm];exact H.left;exact H.right
    apply Hoare.affectation P4 "D"
  · apply Hoare.affectation P3 "R"

def Prog := Program.sequence Prog0 (Program.while (Predicate.le (Expression.var "B") (Expression.var "R")) Prog1)
def P7   := (Predicate.and (Predicate.not (Predicate.le (Expression.var "B") (Expression.var "R"))) P3)

theorem final : Hoare Predicate.true Prog P7 := by
  apply Hoare.sequence Predicate.true P3 P7
  apply tmp0
  unfold P3 P7
  apply Hoare.while
  apply tmp1
