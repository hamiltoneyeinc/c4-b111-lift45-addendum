import C4Q11Lift45Closure

open Finset OddFRS Q11

local notation "V" => Fin 45
local notation "F" => ZMod 3
local notation "I" => Fin 20
local notation "K" => ZMod 2

-- Exact definition-body locks (rfl) preventing silent weakening of core predicates
example (B : V → V → ℕ) :
    IsSRG45 B =
      ((∀ i j, B i j = B j i) ∧ (∀ i, B i i = 0) ∧ (∀ i j, B i j ≤ 1) ∧
       (∀ i, #{t | B i t = 1} = 12) ∧
       (∀ i j, i ≠ j → #{t | B i t = 1 ∧ B j t = 1} = 3)) := rfl

example (B : V → V → ℕ) :
    HasReflectionF3Lift B =
      (∃ c : V → V → F, (∀ i j, c i j = c j i) ∧
        ∀ i j, i ≠ j → ∀ u v, u ≠ v → B i u = 1 → B j u = 1 → B i v = 1 → B j v = 1 →
          c i u - c j u ≠ c i v - c j v) := rfl

example : Lift45 → V → V → ℤ := @edgeSign
example : ∀ (L : Lift45) (i j : V), edgeSign L i j = edgeSign L j i := @edgeSign_symm

example : ∀ L : Lift45, #{i | L.p i = i} = 45 →
    ∃ D : V → ℤ, (∀ i, D i = 1 ∨ D i = -1) ∧
      ((∀ i j, edgeSign L i j = D i * (L.B i j : ℤ) * D j) ∨
       (∀ i j, edgeSign L i j = -(D i * (L.B i j : ℤ) * D j))) :=
  @q11_case1_signing_dichotomy

example : ∀ L : Lift45, #{i | L.p i = i} = 45 →
    ¬ ∃ D : V → ℤ, (∀ i, D i = 1 ∨ D i = -1) ∧
      ∀ i j, edgeSign L i j = D i * (L.B i j : ℤ) * D j :=
  @q11_case1_all_even_impossible

example : ∀ L : Lift45, #{i | L.p i = i} = 45 → IsSRG45 L.B ∧ HasReflectionF3Lift L.B :=
  @q11_case1_reflection_f3_reduction

example : ∀ B : V → V → ℕ, IsSRG45 B → ∀ i j u v : V, i ≠ j → u ≠ v →
    B i u = 1 → B j u = 1 → B i v = 1 → B j v = 1 →
    ∀ y : V → V → F, (∀ p, y p p = 0) →
    (∀ c : V → V → F, (∀ p q, c p q = c q p) →
      ∑ p, ∑ q, y p q * (∑ t with B p t = 1 ∧ B q t = 1, (c p t - c q t)) =
        (c i u - c j u) - (c i v - c j v)) →
    ¬ HasReflectionF3Lift B :=
  @q11_case1_f3_linear_dual_sound

example : ∀ B : V → V → ℕ, IsSRG45 B → ∀ u v : V → V → V,
    (∀ i j, i ≠ j → u i j ≠ v i j ∧
      B i (u i j) = 1 ∧ B j (u i j) = 1 ∧ B i (v i j) = 1 ∧ B j (v i j) = 1) →
    ∀ z : V → V → F, (∀ i, z i i = 0) → (∑ i, ∑ j, z i j) = 1 →
    (∀ c : V → V → F, (∀ p q, c p q = c q p) →
      (∀ p q, p ≠ q → ∑ t with B p t = 1 ∧ B q t = 1, (c p t - c q t) = 0) →
      ∑ i, ∑ j, z i j * ((c i (u i j) - c j (u i j)) - (c i (v i j) - c j (v i j))) ^ 2 = 0) →
    ¬ HasReflectionF3Lift B :=
  @q11_case1_f3_quad_dual_sound

example : ∀ L : Lift45, #{i | L.p i = i} = 5 →
    (∃ g : V → V, (∀ x, L.p x = x → #{i ∈ L.reps | g i = x} = 4) ∧
      ∀ i ∈ L.reps, L.p (g i) = g i ∧ L.B i (g i) = 1 ∧
        ∀ x, L.p x = x →
          (∑ t ∈ L.reps with g t = x, L.H i t) = 2 + (if g i = x then 1 else 0)) ∧
    ∃ C : Fin 10 → Fin 10 → ℤ, (∀ u v, C u v = C v u) ∧ (∀ u, C u u = 0) ∧
      (∀ u v, u ≠ v → C u v = 1 ∨ C u v = -1) ∧
      ∀ u v, ∑ w, C u w * C w v = if u = v then 9 else 0 :=
  @q11_case2_gram_seidel_ten

example : ∀ H : I → I → ℕ, (∀ i j, H i j = H j i) → (∀ i j, H i j ≤ 2) →
    (∀ i, H i i = 0) → (∀ i j, i ≠ j → Even (∑ k, H i k * H k j)) →
    ∀ w : I → I → K, (∀ i j, i ≥ j → w i j = 0) →
    ∀ rhs : I → I → ℕ, (∀ i j, i ≠ j → 2 * rhs i j = ∑ k, H i k * H k j) →
    (∀ x : I → I → K, (∀ i j, x i j = x j i) → (∀ i j, H i j ≠ 1 → x i j = 0) →
      ∑ i, ∑ j, w i j * (∑ k, ((H i k : K) * x k j + x i k * (H k j : K))) = 0) →
    (∑ i, ∑ j, w i j * (rhs i j : K)) = 1 →
    ¬ ∃ S : I → I → ℤ, (∀ i j, S i j = S j i) ∧ (∀ i j, |S i j| = (H i j : ℤ)) ∧
      ∀ i j, ∑ k, S i k * S k j = if i = j then 13 else 0 :=
  @q11_case2_mod4_sound

example : ∀ H : I → I → ℕ, (∀ i j, H i j = H j i) →
    ∀ w : I → I → K, (∀ i j, i ≥ j → w i j = 0) →
    (∀ S : I → I → ℤ, (∀ i j, S i j = S j i) → (∀ i j, |S i j| = (H i j : ℤ)) →
      ∀ q : I → I → ℤ, (∀ i j, i ≠ j → 4 * q i j = ∑ k, S i k * S k j) →
        ∑ i, ∑ j, w i j * (q i j : K) = 1) →
    ¬ ∃ S : I → I → ℤ, (∀ i j, S i j = S j i) ∧ (∀ i j, |S i j| = (H i j : ℤ)) ∧
      ∀ i j, ∑ k, S i k * S k j = if i = j then 13 else 0 :=
  @q11_case2_mod8_sound

example : (∀ L : Lift45, #{i | L.p i = i} ≠ 5) →
    (∀ B : V → V → ℕ, IsSRG45 B → ¬ HasReflectionF3Lift B) →
    C4BookGraph 135 111 → False :=
  @q11_conditional_ramsey_closure
