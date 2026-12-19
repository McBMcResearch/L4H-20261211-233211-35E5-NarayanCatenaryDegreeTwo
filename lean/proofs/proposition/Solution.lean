import Target

private lemma sum_split_zero {k : ℕ} (f : Fin (k + 1) → ℕ) :
    Finset.univ.sum f = f 0 + (Finset.univ.erase (0 : Fin (k + 1))).sum f := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin (k + 1)))]

private lemma sum_weighted_le_k_mul_sum {k : ℕ} (z : Fin (k + 1) → ℕ) :
    (Finset.univ.erase (0 : Fin (k + 1))).sum (fun i => z i * i.val) ≤
      k * (Finset.univ.erase (0 : Fin (k + 1))).sum z := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hv : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  calc z i * i.val ≤ z i * k := Nat.mul_le_mul_left (z i) hv
    _ = k * z i := Nat.mul_comm _ _

private lemma sum_eq_one_exists_indicator {k : ℕ} (f : Fin (k + 1) → ℕ)
    (hf : Finset.univ.sum f = 1) :
    ∃ iu : Fin (k + 1), ∀ i : Fin (k + 1), f i = if i = iu then 1 else 0 := by
  obtain ⟨iu, _, hiu⟩ : ∃ iu ∈ Finset.univ, 0 < f iu := by
    by_contra hnone
    push Not at hnone
    have : Finset.univ.sum f = 0 :=
      Finset.sum_eq_zero (fun i hi => Nat.eq_zero_of_le_zero (hnone i hi))
    omega
  refine ⟨iu, fun i => ?_⟩
  have hle_sum : f iu ≤ Finset.univ.sum f :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ iu)
  have hiu1 : f iu = 1 := by omega
  by_cases hEq : i = iu
  · subst hEq; simp [hiu1]
  · simp only [hEq, ite_false]
    have hpair : f iu + f i ≤ Finset.univ.sum f := by
      have h1 : f iu + f i = ({iu, i} : Finset (Fin (k + 1))).sum f :=
        (Finset.sum_pair (Ne.symm hEq)).symm
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    omega

private lemma coprime_modEq_cancel {a d x y : ℕ} (hcop : Nat.Coprime a d)
    (h : (x * d) % a = (y * d) % a) : x % a = y % a := by
  have hmod : Nat.ModEq a (x * d) (y * d) := h
  have hmod' : Nat.ModEq a x y := Nat.ModEq.cancel_right_of_coprime hcop hmod
  exact hmod'

theorem wishpool_proof : wishpool_target_prop := by
  intro a h d k hd hcop _hk1 _hka hh hk3 hka2
  let generators : Fin (k + 1) → ℕ := fun i => if i = 0 then a else a * h + i.val * d
  let Factorizations (n : ℕ) :=
    {z : Fin (k + 1) → ℕ // Finset.univ.sum (fun i => z i * generators i) = n}
  let distance (z w : Fin (k + 1) → ℕ) : ℕ :=
    max
      (Finset.univ.sum (fun i => z i - min (z i) (w i)))
      (Finset.univ.sum (fun i => w i - min (z i) (w i)))
  have ha_pos : 0 < a := by omega
  have hkp1_lt_a : k + 1 < a := by omega
  let n : ℕ := 2 * a * h + (k + 1) * d
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let i2 : Fin (k + 1) := ⟨2, by omega⟩
  let ikm1 : Fin (k + 1) := ⟨k - 1, by omega⟩
  let ik : Fin (k + 1) := ⟨k, by omega⟩
  have hi1_ne_0 : i1 ≠ 0 := by intro heq; have := congrArg Fin.val heq; simp [i1] at this
  have hi2_ne_0 : i2 ≠ 0 := by intro heq; have := congrArg Fin.val heq; simp [i2] at this
  have hikm1_ne_0 : ikm1 ≠ 0 := by intro heq; have := congrArg Fin.val heq; simp [ikm1] at this; omega
  have hik_ne_0 : ik ≠ 0 := by intro heq; have := congrArg Fin.val heq; simp [ik] at this; omega
  have hi1_ne_ik : i1 ≠ ik := by intro heq; have := congrArg Fin.val heq; simp [i1, ik] at this; omega
  have hi1_ne_i2 : i1 ≠ i2 := by intro heq; have := congrArg Fin.val heq; simp [i1, i2] at this
  have hi1_ne_ikm1 : i1 ≠ ikm1 := by intro heq; have := congrArg Fin.val heq; simp [i1, ikm1] at this; omega
  let z1_fn : Fin (k + 1) → ℕ := fun i => (if i = i1 then 1 else 0) + (if i = ik then 1 else 0)
  have hz1_sum : Finset.univ.sum (fun i => z1_fn i * generators i) = n := by
    have hadd : ∀ i : Fin (k + 1), z1_fn i * generators i =
        (if i = i1 then generators i else 0) + (if i = ik then generators i else 0) := by
      intro i
      dsimp [z1_fn]
      split_ifs <;> ring
    simp_rw [hadd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [generators, hi1_ne_0, hik_ne_0, ite_false, i1, ik, n]
    ring
  let z1 : Factorizations n := ⟨z1_fn, hz1_sum⟩
  let z2_fn : Fin (k + 1) → ℕ := fun i => (if i = i2 then 1 else 0) + (if i = ikm1 then 1 else 0)
  have hz2_sum : Finset.univ.sum (fun i => z2_fn i * generators i) = n := by
    have hadd : ∀ i : Fin (k + 1), z2_fn i * generators i =
        (if i = i2 then generators i else 0) + (if i = ikm1 then generators i else 0) := by
      intro i
      dsimp [z2_fn]
      split_ifs <;> ring
    simp_rw [hadd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [generators, hi2_ne_0, hikm1_ne_0, ite_false, i2, ikm1, n]
    have hsum_idx : 2 + (k - 1) = k + 1 := by omega
    calc (a * h + 2 * d) + (a * h + (k - 1) * d)
        = 2 * a * h + (2 + (k - 1)) * d := by ring
      _ = 2 * a * h + (k + 1) * d := by rw [hsum_idx]
  let z2 : Factorizations n := ⟨z2_fn, hz2_sum⟩
  have hchar : ∀ z : Factorizations n,
      z.val 0 = 0 ∧
      Finset.univ.sum z.val = 2 ∧
      (Finset.univ.erase (0 : Fin (k + 1))).sum (fun i => z.val i * i.val) = k + 1 := by
    intro z
    let E := Finset.univ.erase (0 : Fin (k + 1))
    let S := E.sum z.val
    let T := E.sum (fun i => z.val i * i.val)
    have hzeq : z.val 0 * a + S * (a * h) + T * d = 2 * a * h + (k + 1) * d := by
      have h0 := z.property
      rw [sum_split_zero] at h0
      have hgen0 : generators 0 = a := by simp [generators]
      rw [hgen0] at h0
      have hE : E.sum (fun i => z.val i * generators i) = S * (a * h) + T * d := by
        have hstep : ∀ i ∈ E, z.val i * generators i = z.val i * (a * h) + (z.val i * i.val) * d := by
          intro i hi
          have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
          simp only [generators, hi0, ite_false]
          ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      rw [hE] at h0
      simpa [n, add_assoc] using h0
    have hmod_d : (T * d) % a = ((k + 1) * d) % a := by
      have h1 : (z.val 0 * a + S * (a * h) + T * d) % a = (2 * a * h + (k + 1) * d) % a :=
        congrArg (· % a) hzeq
      have hl : z.val 0 * a + S * (a * h) + T * d = T * d + a * (z.val 0 + S * h) := by ring
      have hr : 2 * a * h + (k + 1) * d = (k + 1) * d + a * (2 * h) := by ring
      rw [hl, hr, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h1
      exact h1
    have hmod : T % a = k + 1 := by
      have hTmod : T % a = (k + 1) % a := coprime_modEq_cancel hcop hmod_d
      rw [hTmod, Nat.mod_eq_of_lt hkp1_lt_a]
    have hT_ge : k + 1 ≤ T := by
      have := Nat.mod_le T a
      omega
    have hS_ge2 : 2 ≤ S := by
      have hTk := sum_weighted_le_k_mul_sum z.val
      change T ≤ k * S at hTk
      by_contra hlt
      have hS1 : S ≤ 1 := by omega
      have : T ≤ k := by nlinarith
      omega
    have hT_eq : T = k + 1 := by
      by_contra hne
      have hq : T = a * (T / a) + T % a := (Nat.div_add_mod T a).symm
      rw [hmod] at hq
      have hdiv_ne : T / a ≠ 0 := by
        intro h0
        rw [h0, mul_zero, zero_add] at hq
        exact hne hq
      have hdiv : 1 ≤ T / a := Nat.pos_of_ne_zero hdiv_ne
      have hT_ge2 : k + 1 + a ≤ T := by nlinarith
      have h1 : 2 * (a * h) ≤ S * (a * h) := Nat.mul_le_mul_right (a * h) hS_ge2
      have h2 : (k + 1) * d + a * d ≤ T * d := by
        have := Nat.mul_le_mul_right d hT_ge2
        linarith
      have had_pos : 0 < a * d := Nat.mul_pos ha_pos hd
      have h1' : 2 * a * h ≤ S * (a * h) := by linarith
      have hz0nn : 0 ≤ z.val 0 * a := Nat.zero_le _
      linarith
    have hcancel : z.val 0 + S * h = 2 * h := by
      have h1 : (z.val 0 + S * h) * a = (2 * h) * a := by
        rw [hT_eq] at hzeq
        nlinarith
      exact Nat.eq_of_mul_eq_mul_right ha_pos h1
    have hS_eq : S = 2 := by nlinarith
    have hz0_eq : z.val 0 = 0 := by nlinarith
    have htot : Finset.univ.sum z.val = 2 := by
      rw [sum_split_zero]
      change z.val 0 + S = 2
      omega
    exact ⟨hz0_eq, htot, hT_eq⟩
  refine ⟨n, ⟨z1⟩, ?_, ?_⟩
  · intro z w
    apply Relation.ReflTransGen.single
    dsimp [distance]
    have hsz := (hchar z).2.1
    have hsw := (hchar w).2.1
    apply max_le
    · calc Finset.univ.sum (fun i => z.val i - min (z.val i) (w.val i))
          ≤ Finset.univ.sum z.val := Finset.sum_le_sum (fun i _ => Nat.sub_le _ _)
        _ = 2 := hsz
    · calc Finset.univ.sum (fun i => w.val i - min (z.val i) (w.val i))
          ≤ Finset.univ.sum w.val := Finset.sum_le_sum (fun i _ => Nat.sub_le _ _)
        _ = 2 := hsw
  · intro B hB
    by_contra hlt
    have hB1 : B ≤ 1 := by omega
    have hstep_eq : ∀ u v : Factorizations n, distance u.val v.val ≤ B → u = v := by
      intro u v hduv
      have hduv1 : distance u.val v.val ≤ 1 := le_trans hduv hB1
      have h1 : Finset.univ.sum (fun i => u.val i - min (u.val i) (v.val i)) ≤ 1 :=
        le_trans (le_max_left _ _) hduv1
      have h2 : Finset.univ.sum (fun i => v.val i - min (u.val i) (v.val i)) ≤ 1 :=
        le_trans (le_max_right _ _) hduv1
      have hsu := (hchar u).2.1
      have hsv := (hchar v).2.1
      have hmin_add_u : Finset.univ.sum (fun i => u.val i - min (u.val i) (v.val i)) +
          Finset.univ.sum (fun i => min (u.val i) (v.val i)) = 2 := by
        rw [← Finset.sum_add_distrib]
        have : ∀ i, u.val i - min (u.val i) (v.val i) + min (u.val i) (v.val i) = u.val i :=
          fun i => Nat.sub_add_cancel (min_le_left _ _)
        simp_rw [this]
        exact hsu
      have hmin_add_v : Finset.univ.sum (fun i => v.val i - min (u.val i) (v.val i)) +
          Finset.univ.sum (fun i => min (u.val i) (v.val i)) = 2 := by
        rw [← Finset.sum_add_distrib]
        have : ∀ i, v.val i - min (u.val i) (v.val i) + min (u.val i) (v.val i) = v.val i :=
          fun i => Nat.sub_add_cancel (min_le_right _ _)
        simp_rw [this]
        exact hsv
      by_cases hm2 : Finset.univ.sum (fun i => min (u.val i) (v.val i)) = 2
      · have hu0 : Finset.univ.sum (fun i => u.val i - min (u.val i) (v.val i)) = 0 := by omega
        have hv0 : Finset.univ.sum (fun i => v.val i - min (u.val i) (v.val i)) = 0 := by omega
        apply Subtype.ext
        funext i
        have hui := Finset.sum_eq_zero_iff.mp hu0 i (Finset.mem_univ i)
        have hvi := Finset.sum_eq_zero_iff.mp hv0 i (Finset.mem_univ i)
        have hle1 : u.val i ≤ min (u.val i) (v.val i) := Nat.sub_eq_zero_iff_le.mp hui
        have hle2 : v.val i ≤ min (u.val i) (v.val i) := Nat.sub_eq_zero_iff_le.mp hvi
        exact le_antisymm (le_trans hle1 (min_le_right _ _)) (le_trans hle2 (min_le_left _ _))
      · have hu1 : Finset.univ.sum (fun i => u.val i - min (u.val i) (v.val i)) = 1 := by omega
        have hv1 : Finset.univ.sum (fun i => v.val i - min (u.val i) (v.val i)) = 1 := by omega
        rcases sum_eq_one_exists_indicator (fun i => u.val i - min (u.val i) (v.val i)) hu1 with ⟨iu, hiu⟩
        rcases sum_eq_one_exists_indicator (fun i => v.val i - min (u.val i) (v.val i)) hv1 with ⟨iv, hiv⟩
        have hTu := (hchar u).2.2
        have hTv := (hchar v).2.2
        have hTu_all : Finset.univ.sum (fun i => u.val i * i.val) = k + 1 := by
          rw [sum_split_zero]; simp [hTu]
        have hTv_all : Finset.univ.sum (fun i => v.val i * i.val) = k + 1 := by
          rw [sum_split_zero]; simp [hTv]
        have hsplit_u : Finset.univ.sum (fun i => u.val i * i.val) =
            iu.val + Finset.univ.sum (fun i => min (u.val i) (v.val i) * i.val) := by
          have hterm : ∀ i : Fin (k + 1), u.val i * i.val =
              (if i = iu then i.val else 0) + min (u.val i) (v.val i) * i.val := by
            intro i
            have hsub := Nat.sub_add_cancel (min_le_left (u.val i) (v.val i))
            have h1 : u.val i * i.val = (u.val i - min (u.val i) (v.val i)) * i.val +
                min (u.val i) (v.val i) * i.val := by
              rw [← add_mul, hsub]
            rw [h1, hiu i]
            split_ifs <;> simp
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hsplit_v : Finset.univ.sum (fun i => v.val i * i.val) =
            iv.val + Finset.univ.sum (fun i => min (u.val i) (v.val i) * i.val) := by
          have hterm : ∀ i : Fin (k + 1), v.val i * i.val =
              (if i = iv then i.val else 0) + min (u.val i) (v.val i) * i.val := by
            intro i
            have hsub := Nat.sub_add_cancel (min_le_right (u.val i) (v.val i))
            have h1 : v.val i * i.val = (v.val i - min (u.val i) (v.val i)) * i.val +
                min (u.val i) (v.val i) * i.val := by
              rw [← add_mul, hsub]
            rw [h1, hiv i]
            split_ifs <;> simp
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hiuv : iu = iv := Fin.ext (by omega)
        apply Subtype.ext
        funext i
        have hu_eq : u.val i = (u.val i - min (u.val i) (v.val i)) + min (u.val i) (v.val i) :=
          (Nat.sub_add_cancel (min_le_left _ _)).symm
        have hv_eq : v.val i = (v.val i - min (u.val i) (v.val i)) + min (u.val i) (v.val i) :=
          (Nat.sub_add_cancel (min_le_right _ _)).symm
        calc u.val i = (u.val i - min (u.val i) (v.val i)) + min (u.val i) (v.val i) := hu_eq
          _ = (v.val i - min (u.val i) (v.val i)) + min (u.val i) (v.val i) := by rw [hiu i, hiv i, hiuv]
          _ = v.val i := hv_eq.symm
    have hreach := hB z1 z2
    have hEq12 : z1 = z2 := by
      exact Relation.ReflTransGen.head_induction_on hreach rfl (fun hstep _ ih => (hstep_eq _ _ hstep).trans ih)
    have hval := congrFun (congrArg Subtype.val hEq12) i1
    simp [z1, z2, z1_fn, z2_fn, hi1_ne_ik, hi1_ne_i2, hi1_ne_ikm1] at hval
