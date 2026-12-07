import SymmetricOffDiagonal
import SymmetricSupertranspose

/-! A word with equal multiplicities in both directions of every
root is fixed by the actual multiplicative supertranspose. -/
namespace SymmetricBalancedWords

open Lean.Grind TensorPresentation HamiltonianPBWComparison
open SymmetricOffDiagonal SymmetricSupertranspose

set_option allowUnsafeReducibility true in
attribute [local reducible] TensorPresentation.envelopingRelations TensorPresentation.symmetricRelations

variable {K : Type} [Field K] {m n : Nat}

private theorem head_swap (a b : Root m n) (w : RootList m n) :
    sWord (K := K) (a::b::w) =
      usigned (rootParity a && rootParity b) (sWord (b::a::w)) := by
  have rel := defining_relation (symmetricRelations (K := K) m n) a b
  change sGen (K := K) a*sGen b = usigned (rootParity a && rootParity b) (sGen b*sGen a)+0 at rel
  rw [AddCommMonoid.add_zero] at rel
  simp only [sWord_cons, ← Semiring.mul_assoc (sGen (K := K) a) (sGen b),
    ← Semiring.mul_assoc (sGen (K := K) b) (sGen a), rel]
  cases rootParity a && rootParity b <;> simp [PBWSupercommutator.signed, Ring.neg_mul]

theorem sign_of_word_permutation {u v : RootList m n} (perm : List.Perm u v) :
    ∃ b : Bool, sWord (K := K) u = usigned b (sWord v) := by
  induction perm with
  | nil => exact ⟨false,rfl⟩
  | cons a perm ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b,?_⟩
    rw [sWord_cons, sWord_cons, h]
    cases b <;> simp [PBWSupercommutator.signed, Ring.mul_neg]
  | swap a b w => exact ⟨rootParity b && rootParity a,head_swap b a w⟩
  | trans p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨xor a b,?_⟩
    rw [ha,hb]
    cases a <;> cases b <;> simp [PBWSupercommutator.signed, AddCommGroup.neg_neg]

theorem theta_word_of_permutation {u v : RootList m n} (perm : List.Perm u v)
    (fixed : theta (sWord (K := K) v) = sWord v) :
    theta (sWord (K := K) u) = sWord u := by
  obtain ⟨b,h⟩ := sign_of_word_permutation (K := K) perm
  rw [h]
  cases b
  · exact fixed
  · change theta (-(sWord (K := K) v)) = -sWord v
    rw [theta_neg, fixed]

private abbrev Paired (w : RootList m n) :=
  ∀ a : Root m n, w.count a = w.count (transpose a)

private theorem transpose_hit (a b : Root m n) : (transpose a == b) = (a == transpose b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    simpa only [transpose_transpose] using congrArg transpose h
  · intro h
    simpa only [transpose_transpose] using congrArg transpose h

private theorem paired_perm {a b : RootList m n} (h : a.Perm b) (p : Paired a) : Paired b := by
  intro r
  rw [← h.count_eq r, ← h.count_eq (transpose r)]
  exact p r

private theorem paired_remove_diagonal (a : Root m n) (w : RootList m n)
    (diag : transpose a=a) (p : Paired (a::w)) : Paired w := by
  intro r
  have h := p r
  have eq := transpose_hit a r
  rw [diag] at eq
  simp only [List.count_cons, eq] at h
  omega

private theorem paired_remove_pair (a : Root m n) (w : RootList m n)
    (p : Paired (a::transpose a::w)) : Paired w := by
  intro r
  have h := p r
  have e := transpose_hit a r
  have f := transpose_hit a (transpose r)
  rw [transpose_transpose] at f
  simp only [List.count_cons, e, f] at h
  omega

/-- Every pair-balanced word is fixed by supertranspose, irrespective of
the particular PBW ordering used to express it. -/
theorem theta_paired_word (w : RootList m n)
    (paired : ∀ i j : Fin (m+n), w.count (i,j) = w.count (j,i)) :
    theta (sWord (K := K) w) = sWord w := by
  have ind : ∀ l (w : RootList m n), w.length=l → Paired w →
      theta (sWord (K := K) w) = sWord w := by
    intro l
    induction l using Nat.strongRecOn with
    | ind l smaller =>
      intro w length paired
      cases w with
      | nil => exact theta_coeff (1 : K)
      | cons a w =>
        by_cases diag : a.1=a.2
        · have dd : transpose a=a := Prod.ext diag.symm diag
          have tail := smaller w.length (by simp at length; omega) w rfl
            (paired_remove_diagonal a w dd paired)
          have head : theta (sGen (K := K) a)=sGen a := by
            obtain ⟨i,j⟩ := a
            have ij : i=j := diag
            subst j
            exact theta_diagonal i
          rw [sWord_cons, theta_mul, head, tail]
        · let b := transpose a
          have ne : a≠b := fun eq => diag (congrArg Prod.fst eq)
          have present : b ∈ a::w := by
            apply List.count_pos_iff.mp
            have value := paired a
            rw [← value]
            exact List.count_pos_iff.mpr (by simp)
          have inner : b ∈ w := (List.mem_cons.mp present).resolve_left (Ne.symm ne)
          let rest := w.erase b
          have perm : (a::w).Perm (a::b::rest) := (List.perm_cons_erase inner).cons a
          have p := paired_remove_pair a rest (paired_perm perm paired)
          have shorter : rest.length < l := by
            change (w.erase b).length < l
            have h := List.length_erase_le (l := w) (a := b)
            simp only [List.length_cons] at length
            omega
          have tail := smaller _ shorter rest rfl p
          apply theta_word_of_permutation (K := K) perm
          simp only [sWord_cons, ← Semiring.mul_assoc (sGen (K := K) a) (sGen b), theta_mul, tail]
          have head := theta_pair (K := K) a
          rw [theta_mul] at head
          exact congrArg (· * sWord rest) head
  apply ind w.length w rfl
  rintro ⟨i,j⟩
  exact paired i j

end SymmetricBalancedWords

#print axioms SymmetricBalancedWords.theta_paired_word
