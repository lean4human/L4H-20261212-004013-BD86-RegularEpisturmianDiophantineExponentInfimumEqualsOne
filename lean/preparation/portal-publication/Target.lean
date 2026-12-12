import Mathlib

def wishpool_target_prop : Prop :=
  let factor {d : ℕ} (word : ℕ → Fin d) (start length : ℕ) : List (Fin d) :=
    List.ofFn (fun i : Fin length => word (start + i.val))
  let isPrefix {d : ℕ} (initial whole : List (Fin d)) : Prop :=
    ∃ tail : List (Fin d), whole = initial ++ tail
  let isRegular (d : ℕ) (word : ℕ → Fin d) : Prop :=
    ∃ (directive : ℕ → Fin d) (runStart : ℕ → ℕ)
      (cycle : Fin d → Fin d) (central : ℕ → List (Fin d)),
      Function.Injective cycle ∧
      runStart 0 = 0 ∧
      (∀ k : ℕ, runStart k < runStart (k + 1)) ∧
      (∀ k : ℕ, ∃ j : Fin d, j.val = k % d ∧
        ∀ i : ℕ, runStart k ≤ i → i < runStart (k + 1) → directive i = cycle j) ∧
      central 0 = [] ∧
      (∀ k : ℕ,
        let next := central k ++ [directive k]
        (central (k + 1)).reverse = central (k + 1) ∧
        isPrefix next (central (k + 1)) ∧
        ∀ palindrome : List (Fin d), palindrome.reverse = palindrome →
          isPrefix next palindrome → (central (k + 1)).length ≤ palindrome.length) ∧
      (∀ block : List (Fin d),
        (∃ i : ℕ, factor word i block.length = block) ↔
        (∃ (k : ℕ) (left right : List (Fin d)), central k = left ++ block ++ right))
  let dio {d : ℕ} (word : ℕ → Fin d) : ENNReal :=
    sSup {rho : ENNReal | ∀ bound : ℕ, ∃ (start period length : ℕ),
      bound ≤ length ∧
      0 < period ∧
      start + period ≤ length ∧
      (∀ i : ℕ, start ≤ i → i + period < length → word i = word (i + period)) ∧
      rho ≤ (length : ENNReal) / ((start + period : ℕ) : ENNReal)}
  ∀ d : ℕ, 2 < d →
    sInf {value : ENNReal | ∃ word : ℕ → Fin d, isRegular d word ∧ value = dio word} = 1
