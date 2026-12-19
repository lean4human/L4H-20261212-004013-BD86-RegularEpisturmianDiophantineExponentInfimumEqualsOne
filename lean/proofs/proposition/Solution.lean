import Target

private def isPref {α : Type*} (u w : List α) : Prop :=
  ∃ t, w = u ++ t

private def isSuf {α : Type*} (u w : List α) : Prop :=
  ∃ t, w = t ++ u

private def isFact {α : Type*} (u w : List α) : Prop :=
  ∃ l r, w = l ++ u ++ r

private lemma isPref_refl {α : Type*} (u : List α) : isPref u u :=
  ⟨[], by simp⟩

private lemma isPref_trans {α : Type*} {u v w : List α}
    (h1 : isPref u v) (h2 : isPref v w) : isPref u w := by
  rcases h1 with ⟨t1, rfl⟩
  rcases h2 with ⟨t2, rfl⟩
  exact ⟨t1 ++ t2, by simp [List.append_assoc]⟩

private lemma isPref_length_le {α : Type*} {u w : List α} (h : isPref u w) :
    u.length ≤ w.length := by
  rcases h with ⟨t, rfl⟩; simp

private lemma isFact_length_le {α : Type*} {u w : List α} (h : isFact u w) :
    u.length ≤ w.length := by
  rcases h with ⟨l, r, rfl⟩; simp; omega

private lemma isPref_eq_take {α : Type*} {u w : List α} (h : isPref u w) :
    u = w.take u.length := by
  rcases h with ⟨t, rfl⟩
  simp

private lemma isPref_of_isPref_of_length_le {α : Type*} {u v w : List α}
    (hu : isPref u w) (hv : isPref v w) (hlen : u.length ≤ v.length) :
    isPref u v := by
  have hu' := isPref_eq_take hu
  have hv' := isPref_eq_take hv
  have htake : (w.take v.length).take u.length = w.take u.length := by
    rw [List.take_take, Nat.min_eq_left hlen]
  refine ⟨(w.take v.length).drop u.length, ?_⟩
  calc v = w.take v.length := hv'
    _ = (w.take v.length).take u.length ++ (w.take v.length).drop u.length :=
        (List.take_append_drop u.length (w.take v.length)).symm
    _ = u ++ (w.take v.length).drop u.length := by rw [htake, ← hu']

private lemma rev_isPref_of_isSuf {α : Type*} {u w : List α}
    (h : isSuf u w) : isPref u.reverse w.reverse := by
  rcases h with ⟨t, rfl⟩
  exact ⟨t.reverse, by simp [List.reverse_append]⟩

private lemma rev_isSuf_of_isPref {α : Type*} {u w : List α}
    (h : isPref u w) : isSuf u.reverse w.reverse := by
  rcases h with ⟨t, rfl⟩
  exact ⟨t.reverse, by simp [List.reverse_append]⟩

private lemma isSuf_eq_of_length_eq {α : Type*} {u v w : List α}
    (hu : isSuf u w) (hv : isSuf v w) (hl : u.length = v.length) : u = v := by
  have h1 := isPref_eq_take (rev_isPref_of_isSuf hu)
  have h2 := isPref_eq_take (rev_isPref_of_isSuf hv)
  have hrev : u.reverse = v.reverse := by
    rw [h1, h2, List.length_reverse, List.length_reverse, hl]
  simpa using congrArg List.reverse hrev

private lemma isSuf_trans {α : Type*} {u v w : List α}
    (h1 : isSuf u v) (h2 : isSuf v w) : isSuf u w := by
  rcases h1 with ⟨t1, rfl⟩
  rcases h2 with ⟨t2, rfl⟩
  exact ⟨t2 ++ t1, by simp [List.append_assoc]⟩

private lemma isFact_of_isPref {α : Type*} {u w : List α} (h : isPref u w) : isFact u w := by
  rcases h with ⟨r, rfl⟩; exact ⟨[], r, by simp⟩

private lemma isFact_trans {α : Type*} {u v w : List α}
    (h1 : isFact u v) (h2 : isFact v w) : isFact u w := by
  rcases h1 with ⟨l1, r1, rfl⟩
  rcases h2 with ⟨l2, r2, rfl⟩
  exact ⟨l2 ++ l1, r1 ++ r2, by simp [List.append_assoc]⟩

private lemma isFact_iff_exists_slice {α : Type*} {u w : List α} :
    isFact u w ↔ ∃ i, i + u.length ≤ w.length ∧ (w.drop i).take u.length = u := by
  constructor
  · rintro ⟨l, r, rfl⟩
    refine ⟨l.length, by simp, ?_⟩
    rw [List.append_assoc, List.drop_left, List.take_left]
  · rintro ⟨i, hi, heq⟩
    refine ⟨w.take i, w.drop (i + u.length), ?_⟩
    have h1 : w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
    have h2 : w.drop i = (w.drop i).take u.length ++ (w.drop i).drop u.length :=
      (List.take_append_drop u.length (w.drop i)).symm
    rw [heq, List.drop_drop] at h2
    rw [List.append_assoc, ← h2, ← h1]

private lemma slice_take_append_left {α : Type*} {a b : List α} {i n : ℕ}
    (h : i + n ≤ a.length) : ((a ++ b).drop i).take n = (a.drop i).take n := by
  rw [List.drop_append, List.take_append_of_le_length (by simp; omega)]

private lemma slice_drop_append_right {α : Type*} {a b : List α} {i : ℕ}
    (h : a.length ≤ i) : (a ++ b).drop i = b.drop (i - a.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

private lemma pal_split_ge2 {α : Type*} {p : List α} {x : α}
    (hp_pal : p.reverse = p) (hp_ge2 : 2 ≤ p.length)
    (hlast : p[p.length - 1]'(by omega) = x)
    (hfirst : p[0]'(by omega) = x) :
    ∃ s : List α, p = [x] ++ s ++ [x] ∧ s.reverse = s := by
  let s := (p.drop 1).take (p.length - 2)
  have hsplit : p = [x] ++ s ++ [x] := by
    apply List.ext_getElem
    · simp [s]; omega
    · intro i hi1 hi2
      by_cases hi0 : i = 0
      · subst hi0; simp [hfirst]
      · by_cases hil : i = p.length - 1
        · subst hil
          have hs_len : ([x] ++ s).length = p.length - 1 := by simp [s]; omega
          rw [List.getElem_append_right (by omega)]
          simp [hlast]
        · have hi_mid : i < ([x] ++ s).length := by simp [s]; omega
          rw [List.getElem_append_left hi_mid]
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_singleton, s, List.getElem_take, List.getElem_drop]
          congr 1; omega
  have hs_pal : s.reverse = s := by
    have h1 := hp_pal
    rw [hsplit] at h1
    simp only [List.reverse_append, List.reverse_singleton, List.append_assoc] at h1
    have h2 : [x] ++ (s.reverse ++ [x]) = [x] ++ (s ++ [x]) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_right (List.append_cancel_left h2)
  exact ⟨s, hsplit, hs_pal⟩



private lemma central_pal {α : Type*} (directive : ℕ → α) (central : ℕ → List α)
    (h0 : central 0 = [])
    (hstep : ∀ k : ℕ,
      let next := central k ++ [directive k]
      (central (k + 1)).reverse = central (k + 1) ∧
      isPref next (central (k + 1)) ∧
      ∀ pal : List α, pal.reverse = pal →
        isPref next pal → (central (k + 1)).length ≤ pal.length) (k : ℕ) : (central k).reverse = central k := by
  cases k with
  | zero => simp [h0]
  | succ k => exact (hstep k).1

private lemma central_pref_succ {α : Type*} (directive : ℕ → α) (central : ℕ → List α)
    (h0 : central 0 = [])
    (hstep : ∀ k : ℕ,
      let next := central k ++ [directive k]
      (central (k + 1)).reverse = central (k + 1) ∧
      isPref next (central (k + 1)) ∧
      ∀ pal : List α, pal.reverse = pal →
        isPref next pal → (central (k + 1)).length ≤ pal.length) (k : ℕ) : isPref (central k) (central (k + 1)) := by
  have ⟨t, ht⟩ := (hstep k).2.1
  exact ⟨[directive k] ++ t, by simpa [List.append_assoc] using ht⟩

private lemma central_pref_mono {α : Type*} (directive : ℕ → α) (central : ℕ → List α)
    (h0 : central 0 = [])
    (hstep : ∀ k : ℕ,
      let next := central k ++ [directive k]
      (central (k + 1)).reverse = central (k + 1) ∧
      isPref next (central (k + 1)) ∧
      ∀ pal : List α, pal.reverse = pal →
        isPref next pal → (central (k + 1)).length ≤ pal.length) {j k : ℕ} (hjk : j ≤ k) : isPref (central j) (central k) := by
  induction hjk with
  | refl => exact isPref_refl _
  | @step m _ ih => exact isPref_trans ih (central_pref_succ directive central h0 hstep m)

private lemma central_length_lt_succ {α : Type*} (directive : ℕ → α) (central : ℕ → List α)
    (h0 : central 0 = [])
    (hstep : ∀ k : ℕ,
      let next := central k ++ [directive k]
      (central (k + 1)).reverse = central (k + 1) ∧
      isPref next (central (k + 1)) ∧
      ∀ pal : List α, pal.reverse = pal →
        isPref next pal → (central (k + 1)).length ≤ pal.length) (k : ℕ) : (central k).length < (central (k + 1)).length := by
  have h := isPref_length_le (hstep k).2.1
  simp at h
  omega

private lemma central_length_strictMono {α : Type*} (directive : ℕ → α) (central : ℕ → List α)
    (h0 : central 0 = [])
    (hstep : ∀ k : ℕ,
      let next := central k ++ [directive k]
      (central (k + 1)).reverse = central (k + 1) ∧
      isPref next (central (k + 1)) ∧
      ∀ pal : List α, pal.reverse = pal →
        isPref next pal → (central (k + 1)).length ≤ pal.length) : StrictMono (fun k => (central k).length) :=
  strictMono_nat_of_lt_succ (central_length_lt_succ directive central h0 hstep)

private lemma central_pal_prefix {α : Type*} (directive : ℕ → α) (central : ℕ → List α)
    (h0 : central 0 = [])
    (hstep : ∀ k : ℕ,
      let next := central k ++ [directive k]
      (central (k + 1)).reverse = central (k + 1) ∧
      isPref next (central (k + 1)) ∧
      ∀ pal : List α, pal.reverse = pal →
        isPref next pal → (central (k + 1)).length ≤ pal.length) (k : ℕ) :
    ∀ p : List α, p.reverse = p → isPref p (central k) → ∃ j ≤ k, p = central j := by
  induction k with
  | zero =>
    intro p _ hp
    rw [h0] at hp
    have hl := isPref_length_le hp
    simp at hl
    exact ⟨0, le_rfl, by rw [h0]; exact hl⟩
  | succ k ih =>
    intro p hpal hp
    by_cases hle : p.length ≤ (central k).length
    · have hp' : isPref p (central k) :=
        isPref_of_isPref_of_length_le hp (central_pref_succ directive central h0 hstep k) hle
      rcases ih p hpal hp' with ⟨j, hj, rfl⟩
      exact ⟨j, Nat.le_succ_of_le hj, rfl⟩
    · have hgt : (central k ++ [directive k]).length ≤ p.length := by simp; omega
      have hnext : isPref (central k ++ [directive k]) p :=
        isPref_of_isPref_of_length_le (hstep k).2.1 hp hgt
      have hmin : (central (k + 1)).length ≤ p.length :=
        (hstep k).2.2 p hpal hnext
      have hp_le : p.length ≤ (central (k + 1)).length := isPref_length_le hp
      refine ⟨k + 1, le_rfl, ?_⟩
      rcases hp with ⟨t, ht⟩
      have ht0 : t.length = 0 := by
        have := congrArg List.length ht; simp at this; omega
      rw [List.eq_nil_of_length_eq_zero ht0, List.append_nil] at ht
      exact ht.symm

private lemma central_mem_directive {α : Type*} (directive : ℕ → α) (central : ℕ → List α)
    (h0 : central 0 = [])
    (hstep : ∀ k : ℕ,
      let next := central k ++ [directive k]
      (central (k + 1)).reverse = central (k + 1) ∧
      isPref next (central (k + 1)) ∧
      ∀ pal : List α, pal.reverse = pal →
        isPref next pal → (central (k + 1)).length ≤ pal.length) (k : ℕ) :
    ∀ c ∈ central k, ∃ i < k, c = directive i := by
  induction k with
  | zero =>
    intro c hc; rw [h0] at hc; simp at hc
  | succ k ih =>
    have hpal_cand : (central k ++ [directive k] ++ central k).reverse =
        central k ++ [directive k] ++ central k := by
      simp [List.reverse_append, central_pal directive central h0 hstep k, List.append_assoc]
    have hpref_cand : isPref (central k ++ [directive k]) (central k ++ [directive k] ++ central k) :=
      ⟨central k, rfl⟩
    have hlen_le : (central (k + 1)).length ≤ 2 * (central k).length + 1 := by
      have h := (hstep k).2.2 _ hpal_cand hpref_cand
      simp at h; omega
    rcases (hstep k).2.1 with ⟨r, hr⟩
    have hrlen : r.length ≤ (central k).length := by
      have := congrArg List.length hr; simp at this; omega
    have hrev_r_pref : isPref r.reverse (central (k + 1)) := by
      rw [← (hstep k).1]
      exact rev_isPref_of_isSuf ⟨central k ++ [directive k], by simpa [List.append_assoc] using hr⟩
    have hrev_r_pref_k : isPref r.reverse (central k) :=
      isPref_of_isPref_of_length_le hrev_r_pref (central_pref_succ directive central h0 hstep k)
        (by simp [hrlen])
    intro c hc
    rw [hr] at hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | rfl) | hc
    · rcases ih c hc with ⟨i, hi, rfl⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    · rcases hrev_r_pref_k with ⟨t, ht⟩
      have hc' : c ∈ central k := by
        rw [ht]; exact List.mem_append_left t (List.mem_reverse.mpr hc)
      rcases ih c hc' with ⟨i, hi, rfl⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩

private lemma central_decomp {α : Type*} (directive : ℕ → α) (central : ℕ → List α)
    (h0 : central 0 = [])
    (hstep : ∀ k : ℕ,
      let next := central k ++ [directive k]
      (central (k + 1)).reverse = central (k + 1) ∧
      isPref next (central (k + 1)) ∧
      ∀ pal : List α, pal.reverse = pal →
        isPref next pal → (central (k + 1)).length ≤ pal.length) (k : ℕ) :
    ∃ r p : List α,
      central k ++ [directive k] = r.reverse ++ p ∧
      central (k + 1) = r.reverse ++ p ++ r ∧
      p.reverse = p ∧
      0 < p.length ∧
      (∀ q : List α, q.reverse = q → isSuf q (central k ++ [directive k]) → q.length ≤ p.length) ∧
      r.length ≤ (central k).length := by
  have hpal_cand : (central k ++ [directive k] ++ central k).reverse =
      central k ++ [directive k] ++ central k := by
    simp [List.reverse_append, central_pal directive central h0 hstep k, List.append_assoc]
  have hlen_le : (central (k + 1)).length ≤ 2 * (central k).length + 1 := by
    have h := (hstep k).2.2 _ hpal_cand ⟨central k, rfl⟩
    simp at h; omega
  rcases (hstep k).2.1 with ⟨r, hr⟩
  have hrlen : r.length ≤ (central k).length := by
    have := congrArg List.length hr; simp at this; omega
  have hrev_r_pref : isPref r.reverse (central (k + 1)) := by
    rw [← (hstep k).1]
    exact rev_isPref_of_isSuf ⟨central k ++ [directive k], by simpa [List.append_assoc] using hr⟩
  have hrev_r_pref_next : isPref r.reverse (central k ++ [directive k]) :=
    isPref_of_isPref_of_length_le hrev_r_pref (hstep k).2.1 (by simp; omega)
  rcases hrev_r_pref_next with ⟨p, hp⟩
  have hC1 : central (k + 1) = r.reverse ++ p ++ r := by
    rw [hr, hp]
  have hp_pal : p.reverse = p := by
    have h1 := (hstep k).1
    rw [hC1] at h1
    simp only [List.reverse_append, List.reverse_reverse, List.append_assoc] at h1
    have h2 : r.reverse ++ (p.reverse ++ r) = r.reverse ++ (p ++ r) := by
      simpa [List.append_assoc] using h1
    have h3 : p.reverse ++ r = p ++ r := List.append_cancel_left h2
    exact List.append_cancel_right h3
  have hp_pos : 0 < p.length := by
    have := congrArg List.length hp; simp at this; omega
  have hp_max : ∀ q : List α, q.reverse = q → isSuf q (central k ++ [directive k]) →
      q.length ≤ p.length := by
    intro q hqpal ⟨s, hs⟩
    have hpal_s : (s ++ q ++ s.reverse).reverse = s ++ q ++ s.reverse := by
      simp [List.reverse_append, hqpal, List.append_assoc]
    have hpref_s : isPref (central k ++ [directive k]) (s ++ q ++ s.reverse) :=
      ⟨s.reverse, by rw [hs]⟩
    have hmin := (hstep k).2.2 _ hpal_s hpref_s
    have hlen_C1 : (central (k + 1)).length = (central k).length + 1 + r.length := by
      rw [hr]; simp; omega
    have hlen_sq : (s ++ q ++ s.reverse).length = (central k).length + 1 + s.length := by
      have h1 := congrArg List.length hs
      simp only [List.length_append, List.length_singleton, List.length_reverse] at h1 ⊢
      omega
    have hlen_hp : r.length + p.length = (central k).length + 1 := by
      have h1 := congrArg List.length hp
      simp only [List.length_append, List.length_singleton, List.length_reverse] at h1
      omega
    have hlen_hs : s.length + q.length = (central k).length + 1 := by
      have h1 := congrArg List.length hs
      simp only [List.length_append, List.length_singleton] at h1
      omega
    omega
  exact ⟨r, p, hp, hC1, hp_pal, hp_pos, hp_max, hrlen⟩

private lemma new_factor_bounds {α : Type*} (directive : ℕ → α) (central : ℕ → List α)
    (h0 : central 0 = [])
    (hstep : ∀ k : ℕ,
      let next := central k ++ [directive k]
      (central (k + 1)).reverse = central (k + 1) ∧
      isPref next (central (k + 1)) ∧
      ∀ pal : List α, pal.reverse = pal →
        isPref next pal → (central (k + 1)).length ≤ pal.length) {k : ℕ} {r p : List α}
    (hp : central k ++ [directive k] = r.reverse ++ p)
    (hC1 : central (k + 1) = r.reverse ++ p ++ r)
    {v : List α} (hv_not : ¬ isFact v (central k))
    {i : ℕ} (hi : i + v.length ≤ (central (k + 1)).length)
    (heq : ((central (k + 1)).drop i).take v.length = v) :
    i ≤ r.length ∧ (central k).length + 1 ≤ i + v.length := by
  have hC1_pref : central (k + 1) = central k ++ ([directive k] ++ r) := by
    rw [hC1, ← hp, List.append_assoc]
  have hC1_suf : central (k + 1) = (r.reverse ++ [directive k]) ++ central k := by
    have h := congrArg List.reverse hC1_pref
    rw [(hstep k).1] at h
    simpa [List.reverse_append, central_pal directive central h0 hstep k, List.append_assoc] using h
  have hlen_C1 : (central (k + 1)).length = r.length + 1 + (central k).length := by
    rw [hC1_suf]; simp only [List.length_append, List.length_reverse, List.length_singleton]
  constructor
  · by_contra hgt
    push Not at hgt
    apply hv_not
    rw [isFact_iff_exists_slice]
    refine ⟨i - (r.length + 1), by omega, ?_⟩
    have hdrop : (central (k + 1)).drop i = (central k).drop (i - (r.length + 1)) := by
      rw [hC1_suf, slice_drop_append_right (by simp; omega)]
      simp only [List.length_append, List.length_reverse, List.length_singleton]
    rw [← hdrop, heq]
  · by_contra hlt
    push Not at hlt
    apply hv_not
    rw [isFact_iff_exists_slice]
    refine ⟨i, by omega, ?_⟩
    have htake : ((central (k + 1)).drop i).take v.length = ((central k).drop i).take v.length := by
      rw [hC1_pref, slice_take_append_left (by omega)]
    rw [← htake, heq]

private lemma new_factor_contains_p {α : Type*} (directive : ℕ → α) (central : ℕ → List α)
    (h0 : central 0 = [])
    (hstep : ∀ k : ℕ,
      let next := central k ++ [directive k]
      (central (k + 1)).reverse = central (k + 1) ∧
      isPref next (central (k + 1)) ∧
      ∀ pal : List α, pal.reverse = pal →
        isPref next pal → (central (k + 1)).length ≤ pal.length) {k : ℕ} {r p : List α}
    (hp : central k ++ [directive k] = r.reverse ++ p)
    (hC1 : central (k + 1) = r.reverse ++ p ++ r)
    {v : List α} (hv : isFact v (central (k + 1))) (hv_not : ¬ isFact v (central k)) :
    ∃ i, i + v.length ≤ (central (k + 1)).length ∧
      ((central (k + 1)).drop i).take v.length = v ∧
      i ≤ r.length ∧ (central k).length + 1 ≤ i + v.length := by
  rw [isFact_iff_exists_slice] at hv
  rcases hv with ⟨i, hi, heq⟩
  have ⟨h1, h2⟩ := new_factor_bounds directive central h0 hstep hp hC1 hv_not hi heq
  exact ⟨i, hi, heq, h1, h2⟩

private lemma pal_suf_ends {α : Type*} (directive : ℕ → α) (central : ℕ → List α)
    (h0 : central 0 = [])
    (hstep : ∀ k : ℕ,
      let next := central k ++ [directive k]
      (central (k + 1)).reverse = central (k + 1) ∧
      isPref next (central (k + 1)) ∧
      ∀ pal : List α, pal.reverse = pal →
        isPref next pal → (central (k + 1)).length ≤ pal.length) {k : ℕ} {r p : List α}
    (hp : central k ++ [directive k] = r.reverse ++ p)
    (hp_pal : p.reverse = p) (hp_pos : 0 < p.length) :
    p[p.length - 1]'(by omega) = directive k ∧ p[0]'hp_pos = directive k := by
  have hlen_hp : r.length + p.length = (central k).length + 1 := by
    have h1 := congrArg List.length hp
    simp only [List.length_append, List.length_singleton, List.length_reverse] at h1
    omega
  have hlast : p[p.length - 1]'(by omega) = directive k := by
    have h1 : (r.reverse ++ p)[(central k).length]'(by simp; omega) =
        (central k ++ [directive k])[(central k).length]'(by simp) := by
      simp [hp]
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by omega)] at h1
    simp only [List.length_reverse] at h1
    have hidx : (central k).length - r.length = p.length - 1 := by omega
    simpa [hidx] using h1
  have hfirst : p[0]'hp_pos = directive k := by
    have h1 : p.reverse[p.length - 1]'(by simp; omega) = p[0]'hp_pos := by
      rw [List.getElem_reverse]
      congr 1; omega
    rw [← h1]
    have h2 : p.reverse[p.length - 1]'(by simp; omega) = p[p.length - 1]'(by omega) := by
      simp [hp_pal]
    rw [h2, hlast]
  exact ⟨hlast, hfirst⟩



private lemma longest_pal_suf_eq {α : Type*} (directive : ℕ → α) (central : ℕ → List α)
    (h0 : central 0 = [])
    (hstep : ∀ k : ℕ,
      let next := central k ++ [directive k]
      (central (k + 1)).reverse = central (k + 1) ∧
      isPref next (central (k + 1)) ∧
      ∀ pal : List α, pal.reverse = pal →
        isPref next pal → (central (k + 1)).length ≤ pal.length) {k : ℕ} {r p : List α}
    (hp : central k ++ [directive k] = r.reverse ++ p)
    (hp_pal : p.reverse = p)
    (hp_pos : 0 < p.length)
    (hp_max : ∀ q : List α, q.reverse = q → isSuf q (central k ++ [directive k]) →
      q.length ≤ p.length) :
    (∀ j < k, directive j ≠ directive k) ∧ p = [directive k] ∨
    ∃ j < k, directive j = directive k ∧ (∀ m, j < m → m < k → directive m ≠ directive k) ∧
      p = [directive k] ++ central j ++ [directive k] := by
  have ⟨hp_last, hp_first⟩ := pal_suf_ends directive central h0 hstep hp hp_pal hp_pos
  by_cases hex : ∃ j < k, directive j = directive k
  · right
    classical
    let S : Finset ℕ := (Finset.range k).filter (fun j => directive j = directive k)
    have hS : S.Nonempty := by
      rcases hex with ⟨j, hjk, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hj⟩⟩
    let j := S.max' hS
    have hj_mem : j ∈ S := Finset.max'_mem S hS
    have hjk : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hdj : directive j = directive k := (Finset.mem_filter.mp hj_mem).2
    have hj_max : ∀ m, j < m → m < k → directive m ≠ directive k := by
      intro m hjm hmk hdm
      have hm_mem : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmk, hdm⟩
      have := Finset.le_max' S m hm_mem
      omega
    refine ⟨j, hjk, hdj, hj_max, ?_⟩
    have hpref_j1 : isPref (central j ++ [directive k]) (central k) := by
      rw [← hdj]
      exact isPref_trans (hstep j).2.1 (central_pref_mono directive central h0 hstep hjk)
    have hsuf_j : isSuf ([directive k] ++ central j) (central k) := by
      have h1 := rev_isSuf_of_isPref hpref_j1
      rw [central_pal directive central h0 hstep k] at h1
      simpa [List.reverse_append, central_pal directive central h0 hstep j] using h1
    have hsuf_q0 : isSuf ([directive k] ++ central j ++ [directive k]) (central k ++ [directive k]) := by
      rcases hsuf_j with ⟨t, ht⟩
      exact ⟨t, by rw [ht]; simp [List.append_assoc]⟩
    have hpal_q0 : ([directive k] ++ central j ++ [directive k]).reverse =
        [directive k] ++ central j ++ [directive k] := by
      simp [List.reverse_append, central_pal directive central h0 hstep j, List.append_assoc]
    have hle1 : ([directive k] ++ central j ++ [directive k]).length ≤ p.length :=
      hp_max _ hpal_q0 hsuf_q0
    have hp_ge2 : 2 ≤ p.length := by simp at hle1; omega
    rcases pal_split_ge2 hp_pal hp_ge2 hp_last hp_first with ⟨s, hp_split, hs_pal⟩
    have hs_suf : isSuf ([directive k] ++ s) (central k) := by
      refine ⟨r.reverse, ?_⟩
      have h1 : central k ++ [directive k] = (r.reverse ++ ([directive k] ++ s)) ++ [directive k] := by
        rw [hp, hp_split]; simp [List.append_assoc]
      exact List.append_cancel_right h1
    have hs_pref : isPref (s ++ [directive k]) (central k) := by
      have h1 := rev_isPref_of_isSuf hs_suf
      rw [central_pal directive central h0 hstep k] at h1
      simpa [List.reverse_append, hs_pal] using h1
    have hs_pref_only : isPref s (central k) :=
      isPref_trans ⟨[directive k], rfl⟩ hs_pref
    rcases central_pal_prefix directive central h0 hstep k s hs_pal hs_pref_only with ⟨i, hik, his⟩
    rw [his] at hs_pref hp_split
    have hi_lt : i < k := by
      have h1 := isPref_length_le hs_pref
      simp at h1
      by_contra hge
      have hieq : i = k := by omega
      subst hieq; omega
    have hpref_i : isPref (central i ++ [directive i]) (central k) :=
      isPref_trans (hstep i).2.1 (central_pref_mono directive central h0 hstep hi_lt)
    have hdi : directive i = directive k := by
      rcases hpref_i with ⟨t1, ht1⟩
      rcases hs_pref with ⟨t2, ht2⟩
      have hEq : central i ++ (directive i :: t1) = central i ++ (directive k :: t2) := by
        simpa [List.append_assoc] using ht1.symm.trans ht2
      exact (List.cons.inj (List.append_cancel_left hEq)).1
    have hi_le_j : i ≤ j := by
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, hdi⟩
      exact Finset.le_max' S i hi_mem
    have hlen_ij : (central i).length ≤ (central j).length :=
      (central_length_strictMono directive central h0 hstep).monotone hi_le_j
    have hle2 : p.length ≤ ([directive k] ++ central j ++ [directive k]).length := by
      rw [hp_split]; simp; omega
    exact isSuf_eq_of_length_eq ⟨r.reverse, hp⟩ hsuf_q0 (le_antisymm hle2 hle1)
  · left
    push Not at hex
    refine ⟨hex, ?_⟩
    have hsuf_1 : isSuf [directive k] (central k ++ [directive k]) := ⟨central k, rfl⟩
    have hlen_1 : p.length ≤ 1 := by
      by_contra hgt
      push Not at hgt
      rcases pal_split_ge2 hp_pal hgt hp_last hp_first with ⟨s, hp_split, _⟩
      have hdk_in_C : directive k ∈ central k := by
        have h1 : central k = r.reverse ++ ([directive k] ++ s) := by
          have : central k ++ [directive k] = (r.reverse ++ ([directive k] ++ s)) ++ [directive k] := by
            rw [hp, hp_split]; simp [List.append_assoc]
          exact List.append_cancel_right this
        rw [h1]; simp
      rcases central_mem_directive directive central h0 hstep k (directive k) hdk_in_C with ⟨j, hjk, hdj⟩
      exact hex j hjk hdj.symm
    exact isSuf_eq_of_length_eq ⟨r.reverse, hp⟩ hsuf_1 (by simp; omega)

private lemma longest_pal_suf_not_factor {α : Type*} (directive : ℕ → α) (central : ℕ → List α)
    (h0 : central 0 = [])
    (hstep : ∀ k : ℕ,
      let next := central k ++ [directive k]
      (central (k + 1)).reverse = central (k + 1) ∧
      isPref next (central (k + 1)) ∧
      ∀ pal : List α, pal.reverse = pal →
        isPref next pal → (central (k + 1)).length ≤ pal.length) :
    ∀ k : ℕ, ∀ r p : List α,
      central k ++ [directive k] = r.reverse ++ p →
      central (k + 1) = r.reverse ++ p ++ r →
      p.reverse = p →
      0 < p.length →
      (∀ q : List α, q.reverse = q → isSuf q (central k ++ [directive k]) → q.length ≤ p.length) →
      ¬ isFact p (central k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r p hp hC1 hp_pal hp_pos hp_max
    rcases longest_pal_suf_eq directive central h0 hstep hp hp_pal hp_pos hp_max with
      ⟨hnew, rfl⟩ | ⟨j, hjk, hdj, hj_max, rfl⟩
    · rintro ⟨l, r', h⟩
      have hmem : directive k ∈ central k := by rw [h]; simp
      rcases central_mem_directive directive central h0 hstep k _ hmem with ⟨i, hik, hi⟩
      exact hnew i hik hi.symm
    · suffices hmain : ∀ m, j ≤ m → m ≤ k → ¬ isFact ([directive k] ++ central j ++ [directive k]) (central m) by
        exact hmain k (le_of_lt hjk) le_rfl
      intro m hjm hmk
      induction m with
      | zero =>
        have : j = 0 := by omega
        subst this
        intro hf
        have hlen := isFact_length_le hf
        simp at hlen
      | succ m ihm =>
        by_cases hjm_eq : j = m + 1
        · rw [← hjm_eq]
          intro hf
          have hlen := isFact_length_le hf
          simp at hlen
        by_cases hm_eq : m = j
        · rw [hm_eq]
          rcases central_decomp directive central h0 hstep j with
            ⟨rj, pj, hpj, hCj1, hpj_pal, hpj_pos, hpj_max, hrj_len⟩
          have hpj_not : ¬ isFact pj (central j) :=
            ih j hjk rj pj hpj hCj1 hpj_pal hpj_pos hpj_max
          intro hf
          have hf_not_j : ¬ isFact ([directive k] ++ central j ++ [directive k]) (central j) := by
            intro hfj
            have hlen := isFact_length_le hfj
            simp at hlen
          rcases new_factor_contains_p directive central h0 hstep hpj hCj1 hf hf_not_j with
            ⟨i, hi_bound, hi_eq, hi_le, hi_ge⟩
          have hlen_Cj1 : (central (j + 1)).length = (central j).length + 1 + rj.length := by
            rw [hCj1, ← hpj]; simp; omega
          have hlen_p : ([directive k] ++ central j ++ [directive k]).length = (central j).length + 2 := by
            simp
          rw [hlen_p, hlen_Cj1] at hi_bound
          by_cases hi0 : i = 0
          · subst hi0
            simp only [List.drop_zero] at hi_eq
            have hpref_p : isPref ([directive k] ++ central j ++ [directive k]) (central (j + 1)) := by
              refine ⟨(central (j + 1)).drop ((central j).length + 2), ?_⟩
              rw [← hi_eq, hlen_p]
              exact (List.take_append_drop _ _).symm
            have h1 : isPref ([directive j] ++ central j) (central (j + 1)) := by
              rw [hdj]
              exact isPref_trans ⟨[directive k], rfl⟩ hpref_p
            have h2 : isPref (central j ++ [directive j]) (central (j + 1)) := (hstep j).2.1
            have heq_shift : [directive j] ++ central j = central j ++ [directive j] := by
              have e1 := isPref_eq_take h1
              have e2 := isPref_eq_take h2
              rw [e1, e2]; simp
            have hall : ∀ c ∈ central j, c = directive j := by
              have hlen_all : ∀ (L : List α) (a : α), a :: L = L ++ [a] → ∀ c ∈ L, c = a := by
                intro L a
                induction L with
                | nil => intro _ _ hc; simp at hc
                | cons b tl ihL =>
                  intro h c hc
                  simp only [List.cons_append, List.cons.injEq] at h
                  rcases h with ⟨rfl, htl⟩
                  simp only [List.mem_cons] at hc
                  rcases hc with rfl | hc
                  · rfl
                  · exact ihL htl c hc
              exact hlen_all (central j) (directive j) (by simpa using heq_shift)
            have hpal_next : (central j ++ [directive j]).reverse = central j ++ [directive j] := by
              apply List.ext_getElem
              · simp
              · intro t ht1 ht2
                have hm1 : (central j ++ [directive j]).reverse[t] = directive j := by
                  have hmem : (central j ++ [directive j]).reverse[t] ∈ central j ++ [directive j] :=
                    List.mem_reverse.mp (List.getElem_mem ht1)
                  simp only [List.mem_append, List.mem_singleton] at hmem
                  rcases hmem with hmem | hmem
                  · exact hall _ hmem
                  · exact hmem
                have hm2 : (central j ++ [directive j])[t] = directive j := by
                  have hmem : (central j ++ [directive j])[t] ∈ central j ++ [directive j] :=
                    List.getElem_mem ht2
                  simp only [List.mem_append, List.mem_singleton] at hmem
                  rcases hmem with hmem | hmem
                  · exact hall _ hmem
                  · exact hmem
                rw [hm1, hm2]
            have hmin := (hstep j).2.2 _ hpal_next (isPref_refl _)
            have hpref_len := isPref_length_le hpref_p
            simp at hmin hpref_len
            omega
          · have hi_pos : 1 ≤ i := by omega
            apply hpj_not
            rw [isFact_iff_exists_slice]
            have hlen_hpj : rj.length + pj.length = (central j).length + 1 := by
              have h1 := congrArg List.length hpj
              simp only [List.length_append, List.length_singleton, List.length_reverse] at h1
              omega
            have hri : i + 1 ≤ rj.length := by omega
            refine ⟨rj.length - (i + 1), by omega, ?_⟩
            have hmid : ((central (j + 1)).drop (i + 1)).take (central j).length = central j := by
              have h1 : (([directive k] ++ central j ++ [directive k]).drop 1).take (central j).length = central j := by
                simp [List.append_assoc]
              rw [← hi_eq, List.drop_take, List.drop_drop, List.take_take, hlen_p] at h1
              have hmin_eq : min (central j).length ((central j).length + 2 - 1) = (central j).length := by omega
              rw [hmin_eq] at h1
              exact h1
            have hpj_slice : ((central (j + 1)).drop rj.length).take pj.length = pj := by
              rw [hCj1, List.append_assoc, List.drop_left' (by simp), List.take_left]
            rw [← hmid, List.drop_take, List.drop_drop, List.take_take]
            have hadd : i + 1 + (rj.length - (i + 1)) = rj.length := by omega
            have hmin2 : min pj.length ((central j).length - (rj.length - (i + 1))) = pj.length := by omega
            rw [hadd, hmin2, hpj_slice]
        · have hjm_lt : j < m := by omega
          have hmk_lt : m < k := by omega
          have hdm_ne : directive m ≠ directive k := hj_max m hjm_lt hmk_lt
          have hf_not_m := ihm (le_of_lt hjm_lt) (le_of_lt hmk_lt)
          rcases central_decomp directive central h0 hstep m with
            ⟨rm, pm, hpm, hCm1, hpm_pal, hpm_pos, hpm_max, hrm_len⟩
          have hpm_not : ¬ isFact pm (central m) :=
            ih m hmk_lt rm pm hpm hCm1 hpm_pal hpm_pos hpm_max
          intro hf
          rcases new_factor_contains_p directive central h0 hstep hpm hCm1 hf hf_not_m with
            ⟨i, hi_bound, hi_eq, hi_le, hi_ge⟩
          have hlen_hpm : rm.length + pm.length = (central m).length + 1 := by
            have h1 := congrArg List.length hpm
            simp only [List.length_append, List.length_singleton, List.length_reverse] at h1
            omega
          have hlen_p : ([directive k] ++ central j ++ [directive k]).length = (central j).length + 2 := by
            simp
          have ⟨hpm_end, hpm_head⟩ := pal_suf_ends directive central h0 hstep hpm hpm_pal hpm_pos
          have hpm_slice : ((central (m + 1)).drop rm.length).take pm.length = pm := by
            rw [hCm1, List.append_assoc, List.drop_left' (by simp), List.take_left]
          have hi_lt : i < rm.length := by
            by_contra hge
            have heq_i : i = rm.length := by omega
            subst heq_i
            have h1 : (central (m + 1))[rm.length]'(by omega) = directive k := by
              have hs : (((central (m + 1)).drop rm.length).take ([directive k] ++ central j ++ [directive k]).length)[0]'(by rw [hi_eq]; simp) =
                  ([directive k] ++ central j ++ [directive k])[0]'(by simp) := by
                simp only [hi_eq]
              simpa using hs
            have h2 : (central (m + 1))[rm.length]'(by omega) = directive m := by
              have hs : (((central (m + 1)).drop rm.length).take pm.length)[0]'(by rw [hpm_slice]; exact hpm_pos) =
                  pm[0]'hpm_pos := by
                simp [hpm_slice]
              rw [hpm_head] at hs
              simpa using hs
            exact hdm_ne (h2.symm.trans h1)
          have hi_gt : (central m).length + 1 < i + ([directive k] ++ central j ++ [directive k]).length := by
            by_contra hle_end
            have heq_end : i + ([directive k] ++ central j ++ [directive k]).length = (central m).length + 1 := by omega
            have h1 : (central (m + 1))[(central m).length]'(by omega) = directive k := by
              have hs : (((central (m + 1)).drop i).take ([directive k] ++ central j ++ [directive k]).length)[(central j).length + 1]'(by rw [hi_eq]; simp) =
                  ([directive k] ++ central j ++ [directive k])[(central j).length + 1]'(by simp) := by
                simp only [hi_eq]
              have hrhs : ([directive k] ++ central j ++ [directive k])[(central j).length + 1]'(by simp) = directive k := by
                rw [List.getElem_append_right (by simp)]
                simp
              rw [hrhs, List.getElem_take, List.getElem_drop] at hs
              have hidx : i + ((central j).length + 1) = (central m).length := by simp at heq_end; omega
              simpa [hidx] using hs
            have h2 : (central (m + 1))[(central m).length]'(by omega) = directive m := by
              have hs : (((central (m + 1)).drop rm.length).take pm.length)[pm.length - 1]'(by rw [hpm_slice]; omega) =
                  pm[pm.length - 1]'(by omega) := by
                simp [hpm_slice]
              rw [hpm_end, List.getElem_take, List.getElem_drop] at hs
              have hidx : rm.length + (pm.length - 1) = (central m).length := by omega
              simpa [hidx] using hs
            exact hdm_ne (h2.symm.trans h1)
          apply hpm_not
          have hpm_in_j : isFact pm (central j) := by
            rw [isFact_iff_exists_slice]
            refine ⟨rm.length - (i + 1), by simp at hi_gt; omega, ?_⟩
            have hmid : ((central (m + 1)).drop (i + 1)).take (central j).length = central j := by
              have h1 : (([directive k] ++ central j ++ [directive k]).drop 1).take (central j).length = central j := by
                simp [List.append_assoc]
              rw [← hi_eq, List.drop_take, List.drop_drop, List.take_take, hlen_p] at h1
              have hmin_eq : min (central j).length ((central j).length + 2 - 1) = (central j).length := by omega
              rw [hmin_eq] at h1
              exact h1
            rw [← hmid, List.drop_take, List.drop_drop, List.take_take]
            have hadd : i + 1 + (rm.length - (i + 1)) = rm.length := by omega
            have hmin2 : min pm.length ((central j).length - (rm.length - (i + 1))) = pm.length := by
              simp at hi_gt; omega
            rw [hadd, hmin2, hpm_slice]
          exact isFact_trans hpm_in_j (isFact_of_isPref (central_pref_mono directive central h0 hstep (le_of_lt hjm_lt)))

private lemma right_special_is_suffix {α : Type*} (directive : ℕ → α) (central : ℕ → List α)
    (h0 : central 0 = [])
    (hstep : ∀ k : ℕ,
      let next := central k ++ [directive k]
      (central (k + 1)).reverse = central (k + 1) ∧
      isPref next (central (k + 1)) ∧
      ∀ pal : List α, pal.reverse = pal →
        isPref next pal → (central (k + 1)).length ≤ pal.length) (k : ℕ) :
    ∀ (u : List α) (a b : α), a ≠ b →
      isFact (u ++ [a]) (central k) → isFact (u ++ [b]) (central k) →
      isSuf u (central k) := by
  induction k with
  | zero =>
    intro u a b _ ha _
    rw [h0] at ha
    have hlen := isFact_length_le ha
    simp at hlen
  | succ k ih =>
    rcases central_decomp directive central h0 hstep k with
      ⟨r, p, hp, hC1, hp_pal, hp_pos, hp_max, hr_len⟩
    have hp_not : ¬ isFact p (central k) :=
      longest_pal_suf_not_factor directive central h0 hstep k r p hp hC1 hp_pal hp_pos hp_max
    have hC_suf : isSuf (central k) (central (k + 1)) := by
      have h1 := rev_isSuf_of_isPref (central_pref_succ directive central h0 hstep k)
      rwa [central_pal directive central h0 hstep k, central_pal directive central h0 hstep (k + 1)] at h1
    have hlen_hp : r.length + p.length = (central k).length + 1 := by
      have h1 := congrArg List.length hp
      simp only [List.length_append, List.length_singleton, List.length_reverse] at h1
      omega
    have hp_slice : ((central (k + 1)).drop r.length).take p.length = p := by
      rw [hC1, List.append_assoc, List.drop_left' (by simp), List.take_left]
    have huniq : ∀ v : List α, ¬ isFact v (central k) →
        ∀ i1 i2,
          i1 + v.length ≤ (central (k + 1)).length →
          ((central (k + 1)).drop i1).take v.length = v →
          i2 + v.length ≤ (central (k + 1)).length →
          ((central (k + 1)).drop i2).take v.length = v →
          i1 = i2 := by
      intro v hv_not i1 i2 h1b h1e h2b h2e
      have ⟨h1l, h1r⟩ := new_factor_bounds directive central h0 hstep hp hC1 hv_not h1b h1e
      have ⟨h2l, h2r⟩ := new_factor_bounds directive central h0 hstep hp hC1 hv_not h2b h2e
      have hp_in_v : (v.drop (r.length - i1)).take p.length = p := by
        rw [← h1e, List.drop_take, List.drop_drop, List.take_take]
        have hadd : i1 + (r.length - i1) = r.length := by omega
        have hmin : min p.length (v.length - (r.length - i1)) = p.length := by omega
        rw [hadd, hmin, hp_slice]
      have hp_at : ((central (k + 1)).drop (i2 + (r.length - i1))).take p.length = p := by
        calc ((central (k + 1)).drop (i2 + (r.length - i1))).take p.length
            = ((((central (k + 1)).drop i2).take v.length).drop (r.length - i1)).take p.length := by
              rw [List.drop_take, List.drop_drop, List.take_take]
              have hmin : min p.length (v.length - (r.length - i1)) = p.length := by omega
              rw [hmin]
          _ = (v.drop (r.length - i1)).take p.length := by rw [h2e]
          _ = p := hp_in_v
      have hp_at_bound : (i2 + (r.length - i1)) + p.length ≤ (central (k + 1)).length := by omega
      have ⟨hj_le, hj_ge⟩ := new_factor_bounds directive central h0 hstep hp hC1 hp_not hp_at_bound hp_at
      omega
    -- Helper for the case where u ++ [x] is NOT in central k while u ++ [y] IS in central (k+1)
    have hcase_new : ∀ (u : List α) (x y : α), x ≠ y →
        isFact (u ++ [x]) (central (k + 1)) → ¬ isFact (u ++ [x]) (central k) →
        isFact (u ++ [y]) (central (k + 1)) → isSuf u (central (k + 1)) := by
      intro u x y hxy hx hx_not hy
      rcases new_factor_contains_p directive central h0 hstep hp hC1 hx hx_not with
        ⟨i, hi_b, hi_e, hi_l, hi_r⟩
      have hu_slice : ((central (k + 1)).drop i).take u.length = u := by
        have h1 : (u ++ [x]).take u.length = u := List.take_left
        rw [← hi_e, List.take_take] at h1
        have hmin : min u.length (u ++ [x]).length = u.length := by simp
        rw [hmin] at h1; exact h1
      by_cases hgt : (central k).length + 1 < i + (u ++ [x]).length
      · have hu_not : ¬ isFact u (central k) := by
          intro hu_in
          apply hp_not
          have hp_in_u : isFact p u := by
            rw [isFact_iff_exists_slice]
            refine ⟨r.length - i, by simp at hgt; omega, ?_⟩
            rw [← hu_slice, List.drop_take, List.drop_drop, List.take_take]
            have hadd : i + (r.length - i) = r.length := by omega
            have hmin : min p.length (u.length - (r.length - i)) = p.length := by simp at hgt; omega
            rw [hadd, hmin, hp_slice]
          exact isFact_trans hp_in_u hu_in
        rw [isFact_iff_exists_slice] at hy
        rcases hy with ⟨i2, hi2_b, hi2_e⟩
        have hu2 : ((central (k + 1)).drop i2).take u.length = u := by
          have h1 : (u ++ [y]).take u.length = u := List.take_left
          rw [← hi2_e, List.take_take] at h1
          have hmin : min u.length (u ++ [y]).length = u.length := by simp
          rw [hmin] at h1; exact h1
        have hieq : i = i2 := huniq u hu_not i i2 (by simp at hi_b; omega) hu_slice (by simp at hi2_b; omega) hu2
        subst hieq
        have hx_el : (central (k + 1))[i + u.length]'(by simp at hi_b; omega) = x := by
          have h1 : (((central (k + 1)).drop i).take (u ++ [x]).length)[u.length]'(by rw [hi_e]; simp) =
              (u ++ [x])[u.length]'(by simp) := by simp only [hi_e]
          rw [List.getElem_take, List.getElem_drop, List.getElem_append_right (le_refl _)] at h1
          simpa using h1
        have hy_el : (central (k + 1))[i + u.length]'(by simp at hi2_b; omega) = y := by
          have h1 : (((central (k + 1)).drop i).take (u ++ [y]).length)[u.length]'(by rw [hi2_e]; simp) =
              (u ++ [y])[u.length]'(by simp) := by simp only [hi2_e]
          rw [List.getElem_take, List.getElem_drop, List.getElem_append_right (le_refl _)] at h1
          simpa using h1
        exact absurd (hx_el.symm.trans hy_el) hxy
      · have hend : i + u.length = (central k).length := by simp at hi_r hgt; omega
        have hC1_pref : central (k + 1) = central k ++ ([directive k] ++ r) := by
          rw [hC1, ← hp, List.append_assoc]
        have hu_suf_k : isSuf u (central k) := by
          refine ⟨(central k).take i, ?_⟩
          have hdrop_eq : (central k).drop i = u := by
            rw [← hu_slice, hC1_pref, slice_take_append_left (by omega)]
            have hlen_drop : ((central k).drop i).length = u.length := by simp; omega
            rw [← hlen_drop, List.take_length]
          rw [← hdrop_eq, List.take_append_drop]
        exact isSuf_trans hu_suf_k hC_suf
    intro u a b hab ha hb
    by_cases ha_in : isFact (u ++ [a]) (central k)
    · by_cases hb_in : isFact (u ++ [b]) (central k)
      · exact isSuf_trans (ih u a b hab ha_in hb_in) hC_suf
      · exact hcase_new u b a hab.symm hb hb_in ha
    · exact hcase_new u a b hab ha ha_in hb


private def wFactor {d : ℕ} (word : ℕ → Fin d) (start length : ℕ) : List (Fin d) :=
  List.ofFn (fun i : Fin length => word (start + i.val))

private lemma wFactor_succ {d : ℕ} (word : ℕ → Fin d) (start n : ℕ) :
    wFactor word start (n + 1) = wFactor word start n ++ [word (start + n)] := by
  unfold wFactor
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

private lemma factor_card_le {word : ℕ → Fin 3}
    (hrs : ∀ N (u1 u2 : List (Fin 3)), u1.length = N → u2.length = N →
      (∃ a1 b1, a1 ≠ b1 ∧ (∃ i, wFactor word i (N + 1) = u1 ++ [a1]) ∧
        (∃ i, wFactor word i (N + 1) = u1 ++ [b1])) →
      (∃ a2 b2, a2 ≠ b2 ∧ (∃ i, wFactor word i (N + 1) = u2 ++ [a2]) ∧
        (∃ i, wFactor word i (N + 1) = u2 ++ [b2])) →
      u1 = u2) :
    ∀ N M : ℕ, ((Finset.range M).image (fun i => wFactor word i N)).card ≤ 2 * N + 1 := by
  intro N
  induction N with
  | zero =>
    intro M
    have hsub : (Finset.range M).image (fun i => wFactor word i 0) ⊆ {[]} := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      simp [wFactor]
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ N ih =>
    intro M
    classical
    let S := (Finset.range M).image (fun i => wFactor word i (N + 1))
    let P := (Finset.range M).image (fun i => wFactor word i N)
    have hP_card : P.card ≤ 2 * N + 1 := ih M
    have hmaps : ∀ v ∈ S, v.take N ∈ P := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
      rw [wFactor_succ, List.take_left' (by simp [wFactor])]
    have hcard_eq : S.card = ∑ u ∈ P, (S.filter (fun v => v.take N = u)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hv => ⟨v.take N, hmaps v hv, hv, rfl⟩, fun ⟨_, _, hv, _⟩ => hv⟩
      · intro u1 _ u2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
    have hfiber_le3 : ∀ u ∈ P, (S.filter (fun v => v.take N = u)).card ≤ 3 := by
      intro u _
      let F := S.filter (fun v => v.take N = u)
      have hsub : F ⊆ Finset.univ.image (fun a : Fin 3 => u ++ [a]) := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvS, htake⟩
        rcases Finset.mem_image.mp hvS with ⟨i, _, rfl⟩
        refine Finset.mem_image.mpr ⟨word (i + N), Finset.mem_univ _, ?_⟩
        rw [wFactor_succ] at htake ⊢
        rw [List.take_left' (by simp [wFactor])] at htake
        rw [htake]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hfiber_uniq : ∀ u1 ∈ P, ∀ u2 ∈ P,
        2 ≤ (S.filter (fun v => v.take N = u1)).card →
        2 ≤ (S.filter (fun v => v.take N = u2)).card →
        u1 = u2 := by
      intro u1 hu1 u2 hu2 hc1 hc2
      have hlen1 : u1.length = N := by
        rcases Finset.mem_image.mp hu1 with ⟨i, _, rfl⟩; simp [wFactor]
      have hlen2 : u2.length = N := by
        rcases Finset.mem_image.mp hu2 with ⟨i, _, rfl⟩; simp [wFactor]
      have mk_rs : ∀ u, u.length = N → 2 ≤ (S.filter (fun v => v.take N = u)).card →
          ∃ a b, a ≠ b ∧ (∃ i, wFactor word i (N + 1) = u ++ [a]) ∧
            (∃ i, wFactor word i (N + 1) = u ++ [b]) := by
        intro u hlen hc
        rcases Finset.one_lt_card.mp (by omega : 1 < (S.filter (fun v => v.take N = u)).card) with
          ⟨v1, hv1, v2, hv2, hvne⟩
        rcases Finset.mem_filter.mp hv1 with ⟨hv1S, ht1⟩
        rcases Finset.mem_filter.mp hv2 with ⟨hv2S, ht2⟩
        rcases Finset.mem_image.mp hv1S with ⟨i1, _, rfl⟩
        rcases Finset.mem_image.mp hv2S with ⟨i2, _, rfl⟩
        rw [wFactor_succ, List.take_left' (by simp [wFactor])] at ht1
        rw [wFactor_succ, List.take_left' (by simp [wFactor])] at ht2
        refine ⟨word (i1 + N), word (i2 + N), ?_, ⟨i1, by rw [wFactor_succ, ht1]⟩,
          ⟨i2, by rw [wFactor_succ, ht2]⟩⟩
        intro hab
        apply hvne
        rw [wFactor_succ, wFactor_succ, ht1, ht2, hab]
      exact hrs N u1 u2 hlen1 hlen2 (mk_rs u1 hlen1 hc1) (mk_rs u2 hlen2 hc2)
    have hsum_le : ∑ u ∈ P, (S.filter (fun v => v.take N = u)).card ≤ P.card + 2 := by
      by_cases hex : ∃ u0 ∈ P, 2 ≤ (S.filter (fun v => v.take N = u0)).card
      · rcases hex with ⟨u0, hu0, hc0⟩
        rw [← Finset.add_sum_erase _ _ hu0]
        have hrest : ∑ u ∈ P.erase u0, (S.filter (fun v => v.take N = u)).card ≤ (P.erase u0).card := by
          calc ∑ u ∈ P.erase u0, (S.filter (fun v => v.take N = u)).card
              ≤ ∑ _u ∈ P.erase u0, 1 := by
                apply Finset.sum_le_sum
                intro u hu
                have hne : u ≠ u0 := Finset.ne_of_mem_erase hu
                have huP : u ∈ P := Finset.mem_of_mem_erase hu
                by_contra hgt
                push Not at hgt
                exact hne (hfiber_uniq u huP u0 hu0 hgt hc0)
            _ = (P.erase u0).card := by simp
        have h1 := hfiber_le3 u0 hu0
        have h2 : (P.erase u0).card + 1 = P.card := Finset.card_erase_add_one hu0
        omega
      · push Not at hex
        calc ∑ u ∈ P, (S.filter (fun v => v.take N = u)).card
            ≤ ∑ _u ∈ P, 1 := by
              apply Finset.sum_le_sum
              intro u hu
              have := hex u hu
              omega
          _ = P.card := by simp
          _ ≤ P.card + 2 := by omega
    rw [hcard_eq]
    omega


theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro htarget
  have h3 := htarget 3 (by decide)
  have hge : ((4 : ENNReal) / 3) ≤
      sInf {value : ENNReal | ∃ word : ℕ → Fin 3,
        (∃ (directive : ℕ → Fin 3) (runStart : ℕ → ℕ)
          (cycle : Fin 3 → Fin 3) (central : ℕ → List (Fin 3)),
          Function.Injective cycle ∧
          runStart 0 = 0 ∧
          (∀ k : ℕ, runStart k < runStart (k + 1)) ∧
          (∀ k : ℕ, ∃ j : Fin 3, j.val = k % 3 ∧
            ∀ i : ℕ, runStart k ≤ i → i < runStart (k + 1) → directive i = cycle j) ∧
          central 0 = [] ∧
          (∀ k : ℕ,
            let next := central k ++ [directive k]
            (central (k + 1)).reverse = central (k + 1) ∧
            (∃ tail, central (k + 1) = next ++ tail) ∧
            ∀ palindrome : List (Fin 3), palindrome.reverse = palindrome →
              (∃ tail, palindrome = next ++ tail) → (central (k + 1)).length ≤ palindrome.length) ∧
          (∀ block : List (Fin 3),
            (∃ i : ℕ, List.ofFn (fun j : Fin block.length => word (i + j.val)) = block) ↔
            (∃ (k : ℕ) (left right : List (Fin 3)), central k = left ++ block ++ right))) ∧
        value = sSup {rho : ENNReal | ∀ bound : ℕ, ∃ (start period length : ℕ),
          bound ≤ length ∧
          0 < period ∧
          start + period ≤ length ∧
          (∀ i : ℕ, start ≤ i → i + period < length → word i = word (i + period)) ∧
          rho ≤ (length : ENNReal) / ((start + period : ℕ) : ENNReal)}} := by
    apply le_sInf
    rintro value ⟨word, ⟨directive, runStart, cycle, central, _, _, _, _, h0, hstep, hlang⟩, rfl⟩
    apply le_sSup
    intro bound
    have hrs : ∀ N (u1 u2 : List (Fin 3)), u1.length = N → u2.length = N →
        (∃ a1 b1, a1 ≠ b1 ∧ (∃ i, wFactor word i (N + 1) = u1 ++ [a1]) ∧
          (∃ i, wFactor word i (N + 1) = u1 ++ [b1])) →
        (∃ a2 b2, a2 ≠ b2 ∧ (∃ i, wFactor word i (N + 1) = u2 ++ [a2]) ∧
          (∃ i, wFactor word i (N + 1) = u2 ++ [b2])) →
        u1 = u2 := by
      intro N u1 u2 hl1 hl2 ⟨a1, b1, hab1, ⟨i1a, hi1a⟩, ⟨i1b, hi1b⟩⟩ ⟨a2, b2, hab2, ⟨i2a, hi2a⟩, ⟨i2b, hi2b⟩⟩
      have to_central : ∀ (u : List (Fin 3)) (a : Fin 3), u.length = N →
          (∃ i, wFactor word i (N + 1) = u ++ [a]) →
          ∃ k, isFact (u ++ [a]) (central k) := by
        intro u a hlu ⟨i, hi⟩
        have hlen_ua : (u ++ [a]).length = N + 1 := by simp [hlu]
        have h1 : ∃ i, List.ofFn (fun j : Fin (u ++ [a]).length => word (i + j.val)) = u ++ [a] := by
          refine ⟨i, ?_⟩
          rw [← hi]
          unfold wFactor
          apply List.ext_getElem
          · simp [hlen_ua]
          · intro t ht1 ht2
            simp
        rcases (hlang (u ++ [a])).mp h1 with ⟨k, l, r, hk⟩
        exact ⟨k, l, r, hk⟩
      rcases to_central u1 a1 hl1 ⟨i1a, hi1a⟩ with ⟨k1, hk1⟩
      rcases to_central u1 b1 hl1 ⟨i1b, hi1b⟩ with ⟨k2, hk2⟩
      rcases to_central u2 a2 hl2 ⟨i2a, hi2a⟩ with ⟨k3, hk3⟩
      rcases to_central u2 b2 hl2 ⟨i2b, hi2b⟩ with ⟨k4, hk4⟩
      let K := max (max k1 k2) (max k3 k4)
      have lift : ∀ {v k}, k ≤ K → isFact v (central k) → isFact v (central K) :=
        fun hle hf => isFact_trans hf (isFact_of_isPref
          (central_pref_mono directive central h0 hstep hle))
      have hs1 : isSuf u1 (central K) :=
        right_special_is_suffix directive central h0 hstep K u1 a1 b1 hab1
          (lift (le_trans (le_max_left _ _) (le_max_left _ _)) hk1)
          (lift (le_trans (le_max_right _ _) (le_max_left _ _)) hk2)
      have hs2 : isSuf u2 (central K) :=
        right_special_is_suffix directive central h0 hstep K u2 a2 b2 hab2
          (lift (le_trans (le_max_left _ _) (le_max_right _ _)) hk3)
          (lift (le_trans (le_max_right _ _) (le_max_right _ _)) hk4)
      exact isSuf_eq_of_length_eq hs1 hs2 (hl1.trans hl2.symm)
    let N := max bound 1
    have hN_pos : 1 ≤ N := le_max_right _ _
    have hN_bound : bound ≤ N := le_max_left _ _
    let M := 2 * N + 2
    have hcard : ((Finset.range M).image (fun i => wFactor word i N)).card < (Finset.range M).card := by
      rw [Finset.card_range]
      have := factor_card_le hrs N M
      omega
    rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (fun i hi => Finset.mem_image_of_mem _ hi) with ⟨i, hi, j, hj, hij_ne, hfeq⟩
    have hi_lt : i < M := Finset.mem_range.mp hi
    have hj_lt : j < M := Finset.mem_range.mp hj
    wlog hij : i < j generalizing i j
    · exact this j hj i hi hij_ne.symm hfeq.symm hj_lt hi_lt (by omega)
    refine ⟨i, j - i, j + N, by omega, by omega, by omega, ?_, ?_⟩
    · intro t hti htl
      have hr : t - i < N := by omega
      have h1 : (wFactor word i N)[t - i]'(by simp [wFactor]; omega) =
          (wFactor word j N)[t - i]'(by simp [wFactor]; omega) := by
        simp [hfeq]
      simp only [wFactor, List.getElem_ofFn] at h1
      have ha : i + (t - i) = t := by omega
      have hb : j + (t - i) = t + (j - i) := by omega
      rw [ha, hb] at h1
      exact h1
    · have hij_sum : i + (j - i) = j := by omega
      rw [hij_sum]
      have hj_pos : 0 < j := by omega
      have hj_le : j ≤ 2 * N + 1 := by omega
      have hnat : 4 * j ≤ (j + N) * 3 := by omega
      have hne3 : (3 : ENNReal) ≠ 0 := by norm_num
      have hne3_top : (3 : ENNReal) ≠ ⊤ := by norm_num
      have hnej : (j : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnej_top : (j : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top j
      rw [ENNReal.le_div_iff_mul_le (Or.inl hnej) (Or.inl hnej_top),
          div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
          ENNReal.div_le_iff_le_mul (Or.inl hne3) (Or.inl hne3_top)]
      exact_mod_cast hnat
  rw [h3] at hge
  have h1 : (4 : ENNReal) ≤ 3 := by
    have := (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).mp hge
    simpa using this
  have h2 : (4 : ℕ) ≤ 3 := by exact_mod_cast h1
  omega
