import Mathlib
import Target

private lemma sum_eq_one_exists {n : ℕ} {f : Fin n → ℕ} (hf : ∑ i : Fin n, f i = 1) :
    ∃ i₀ : Fin n, ∀ i : Fin n, f i = if i = i₀ then 1 else 0 := by
  have hne : ∃ i₀ : Fin n, f i₀ ≠ 0 := by
    by_contra hall
    have hzero : ∀ i : Fin n, f i = 0 := fun i => by
      by_contra h
      exact hall ⟨i, h⟩
    simp [hzero] at hf
  obtain ⟨i₀, hi₀⟩ := hne
  refine ⟨i₀, fun i => ?_⟩
  have hle : f i₀ ≤ ∑ j : Fin n, f j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i₀)
  have hi₀_eq : f i₀ = 1 := by omega
  by_cases hi : i = i₀
  · subst hi; simp [hi₀_eq]
  · simp only [hi, ↓reduceIte]
    have hpair : f i₀ + f i ≤ ∑ j : Fin n, f j := by
      have hsub : ({i₀, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => Nat.zero_le (f j))
      rwa [Finset.sum_pair (Ne.symm hi)] at h1
    omega

theorem wishpool_solution : wishpool_target_prop := by
  intro a h d k hd hcop _ _ hh hk3 hka
  dsimp only
  let generators : Fin (k + 1) → ℕ := fun i => if i = 0 then a else a * h + i.val * d
  let n : ℕ := 2 * a * h + (k + 1) * d
  let z₁_fun : Fin (k + 1) → ℕ :=
    fun i => (if i.val = 1 then 1 else 0) + (if i.val = k then 1 else 0)
  let z₂_fun : Fin (k + 1) → ℕ :=
    fun i => (if i.val = 2 then 1 else 0) + (if i.val = k - 1 then 1 else 0)
  have hsum_ind : ∀ (m : ℕ) (hm : m ≤ k),
      (∑ i : Fin (k + 1), (if i.val = m then 1 else 0) * generators i) =
        generators ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m hm
    rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_of_le hm⟩]
    · simp
    · intro j _ hj
      have hne : j.val ≠ m := fun hval => hj (Fin.ext hval)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hz₁_fac : (∑ i : Fin (k + 1), z₁_fun i * generators i) = n := by
    simp only [z₁_fun, Nat.add_mul, Finset.sum_add_distrib]
    rw [hsum_ind 1 (by omega), hsum_ind k le_rfl]
    have h1ne : (⟨1, by omega⟩ : Fin (k + 1)) ≠ 0 := by intro h0; cases h0
    have hkne : (⟨k, by omega⟩ : Fin (k + 1)) ≠ 0 := by
      intro h0
      have : k = 0 := congrArg Fin.val h0
      omega
    simp only [generators, h1ne, hkne, ↓reduceIte, n]
    ring
  have hz₂_fac : (∑ i : Fin (k + 1), z₂_fun i * generators i) = n := by
    simp only [z₂_fun, Nat.add_mul, Finset.sum_add_distrib]
    rw [hsum_ind 2 (by omega), hsum_ind (k - 1) (by omega)]
    have h2ne : (⟨2, by omega⟩ : Fin (k + 1)) ≠ 0 := by intro h0; cases h0
    have hkmne : (⟨k - 1, by omega⟩ : Fin (k + 1)) ≠ 0 := by
      intro h0
      have : k - 1 = 0 := congrArg Fin.val h0
      omega
    simp only [generators, h2ne, hkmne, ↓reduceIte, n]
    have hksub : 2 + (k - 1) = k + 1 := by omega
    calc (a * h + 2 * d) + (a * h + (k - 1) * d)
        = 2 * a * h + (2 + (k - 1)) * d := by ring
      _ = 2 * a * h + (k + 1) * d := by rw [hksub]
  have hfac_props : ∀ z : {z : Fin (k + 1) → ℕ // Finset.univ.sum (fun i => z i * generators i) = n},
      (∑ i : Fin (k + 1), z.val i) = 2 ∧ (∑ i : Fin (k + 1), z.val i * i.val) = k + 1 := by
    intro z
    let S : ℕ := ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), z.val i
    let W : ℕ := ∑ i : Fin (k + 1), z.val i * i.val
    have hdecomp : (z.val 0 + S * h) * a + W * d = 2 * h * a + (k + 1) * d := by
      have hsplit : ∑ i : Fin (k + 1), z.val i * generators i =
          z.val 0 * generators 0 + ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), z.val i * generators i :=
        (Finset.add_sum_erase Finset.univ (fun i => z.val i * generators i) (Finset.mem_univ 0)).symm
      have hgen0 : generators 0 = a := by simp [generators]
      have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), z.val i * generators i =
          S * (a * h) + ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), z.val i * i.val * d := by
        have h1 : ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), z.val i * generators i =
            ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), (z.val i * (a * h) + z.val i * i.val * d) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
          simp only [generators, hi0, ↓reduceIte]
          ring
        rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hWsplit : W = ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), z.val i * i.val := by
        have h1 := (Finset.add_sum_erase Finset.univ (fun i : Fin (k + 1) => z.val i * i.val) (Finset.mem_univ 0)).symm
        simpa [W] using h1
      have hWmul : ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), z.val i * i.val * d = W * d := by
        rw [← Finset.sum_mul, ← hWsplit]
      have htot := z.property
      rw [hsplit, hgen0, hrest, hWmul] at htot
      dsimp only [n] at htot
      linarith
    have hWmod : W ≡ k + 1 [MOD a] := by
      have h1 : W * d ≡ (k + 1) * d [MOD a] := by
        change (W * d) % a = ((k + 1) * d) % a
        have hL : ((z.val 0 + S * h) * a + W * d) % a = (W * d) % a := by
          rw [Nat.mul_comm (z.val 0 + S * h) a, Nat.mul_add_mod]
        have hR : (2 * h * a + (k + 1) * d) % a = ((k + 1) * d) % a := by
          rw [Nat.mul_comm (2 * h) a, Nat.mul_add_mod]
        rw [← hL, ← hR, hdecomp]
      exact Nat.ModEq.cancel_right_of_coprime hcop h1
    have hWge : k + 1 ≤ W := by
      have hmod : W % a = (k + 1) % a := hWmod
      have hlt : k + 1 < a := by omega
      rw [Nat.mod_eq_of_lt hlt] at hmod
      have hle : W % a ≤ W := Nat.mod_le W a
      omega
    have hSle2 : S ≤ 2 := by
      by_contra hgt
      have hS3 : 3 ≤ S := by omega
      have h1 : 3 * h * a ≤ (z.val 0 + S * h) * a := by
        have : 3 * h ≤ z.val 0 + S * h := by nlinarith
        exact Nat.mul_le_mul_right a this
      have h2 : (k + 1) * d ≤ W * d := Nat.mul_le_mul_right d hWge
      have ha_pos : 0 < a := by omega
      nlinarith
    have hWleSk : W ≤ S * k := by
      have hWsplit : W = ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), z.val i * i.val := by
        have h1 := (Finset.add_sum_erase Finset.univ (fun i : Fin (k + 1) => z.val i * i.val) (Finset.mem_univ 0)).symm
        simpa [W] using h1
      rw [hWsplit]
      calc ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), z.val i * i.val
          ≤ ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), z.val i * k := by
            apply Finset.sum_le_sum
            intro i _
            exact Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp i.isLt)
        _ = S * k := by rw [← Finset.sum_mul]
    have hS2 : S = 2 := by
      have hSge2 : 2 ≤ S := by nlinarith
      omega
    have hz0 : z.val 0 = 0 := by
      have hWmul : (k + 1) * d ≤ W * d := Nat.mul_le_mul_right d hWge
      have h1 : z.val 0 * a = 0 := by
        rw [hS2, Nat.add_mul] at hdecomp
        omega
      have ha_pos : 0 < a := by omega
      nlinarith
    have hWeq : W = k + 1 := by
      rw [hS2, hz0] at hdecomp
      nlinarith
    have hsum : (∑ i : Fin (k + 1), z.val i) = 2 := by
      have h1 := (Finset.add_sum_erase Finset.univ z.val (Finset.mem_univ 0)).symm
      rw [h1, hz0, zero_add]
      exact hS2
    exact ⟨hsum, hWeq⟩
  refine ⟨n, ⟨⟨z₁_fun, hz₁_fac⟩⟩, ?_, ?_⟩
  · intro z w
    apply Relation.ReflTransGen.single
    have hz := (hfac_props z).1
    have hw := (hfac_props w).1
    have hle1 : Finset.univ.sum (fun i => z.val i - min (z.val i) (w.val i)) ≤ 2 := by
      calc Finset.univ.sum (fun i => z.val i - min (z.val i) (w.val i))
          ≤ Finset.univ.sum (fun i => z.val i) :=
            Finset.sum_le_sum (fun i _ => Nat.sub_le _ _)
        _ = 2 := hz
    have hle2 : Finset.univ.sum (fun i => w.val i - min (z.val i) (w.val i)) ≤ 2 := by
      calc Finset.univ.sum (fun i => w.val i - min (z.val i) (w.val i))
          ≤ Finset.univ.sum (fun i => w.val i) :=
            Finset.sum_le_sum (fun i _ => Nat.sub_le _ _)
        _ = 2 := hw
    exact max_le hle1 hle2
  · intro B hB
    by_contra hlt
    have hB1 : B ≤ 1 := by omega
    have hstep_eq : ∀ u v : {z : Fin (k + 1) → ℕ // Finset.univ.sum (fun i => z i * generators i) = n},
        max (Finset.univ.sum (fun i => u.val i - min (u.val i) (v.val i)))
            (Finset.univ.sum (fun i => v.val i - min (u.val i) (v.val i))) ≤ B → u = v := by
      intro u v huv
      have hu := hfac_props u
      have hv := hfac_props v
      have hdu : Finset.univ.sum (fun i => u.val i - min (u.val i) (v.val i)) ≤ 1 :=
        le_trans (le_max_left _ _) (le_trans huv hB1)
      have hdv : Finset.univ.sum (fun i => v.val i - min (u.val i) (v.val i)) ≤ 1 :=
        le_trans (le_max_right _ _) (le_trans huv hB1)
      have hsum_u : Finset.univ.sum (fun i => u.val i - min (u.val i) (v.val i)) +
          Finset.univ.sum (fun i => min (u.val i) (v.val i)) = 2 := by
        rw [← Finset.sum_add_distrib]
        have : ∀ i, u.val i - min (u.val i) (v.val i) + min (u.val i) (v.val i) = u.val i :=
          fun i => Nat.sub_add_cancel (min_le_left _ _)
        simp_rw [this]
        exact hu.1
      have hsum_v : Finset.univ.sum (fun i => v.val i - min (u.val i) (v.val i)) +
          Finset.univ.sum (fun i => min (u.val i) (v.val i)) = 2 := by
        rw [← Finset.sum_add_distrib]
        have : ∀ i, v.val i - min (u.val i) (v.val i) + min (u.val i) (v.val i) = v.val i :=
          fun i => Nat.sub_add_cancel (min_le_right _ _)
        simp_rw [this]
        exact hv.1
      by_cases hdu0 : Finset.univ.sum (fun i => u.val i - min (u.val i) (v.val i)) = 0
      · have hdv0 : Finset.univ.sum (fun i => v.val i - min (u.val i) (v.val i)) = 0 := by omega
        apply Subtype.ext
        funext i
        have h1 : u.val i - min (u.val i) (v.val i) = 0 :=
          (Finset.sum_eq_zero_iff.mp hdu0) i (Finset.mem_univ i)
        have h2 : v.val i - min (u.val i) (v.val i) = 0 :=
          (Finset.sum_eq_zero_iff.mp hdv0) i (Finset.mem_univ i)
        omega
      · have hdu1 : Finset.univ.sum (fun i => u.val i - min (u.val i) (v.val i)) = 1 := by omega
        have hdv1 : Finset.univ.sum (fun i => v.val i - min (u.val i) (v.val i)) = 1 := by omega
        obtain ⟨i₀, hi₀⟩ := sum_eq_one_exists hdu1
        obtain ⟨j₀, hj₀⟩ := sum_eq_one_exists hdv1
        have hWu : (∑ i : Fin (k + 1), min (u.val i) (v.val i) * i.val) + i₀.val = k + 1 := by
          have : ∑ i : Fin (k + 1), u.val i * i.val =
              (∑ i : Fin (k + 1), min (u.val i) (v.val i) * i.val) +
              (∑ i : Fin (k + 1), (u.val i - min (u.val i) (v.val i)) * i.val) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [← Nat.add_mul, Nat.add_sub_of_le (min_le_left _ _)]
          have h2 : ∑ i : Fin (k + 1), (u.val i - min (u.val i) (v.val i)) * i.val = i₀.val := by
            simp_rw [hi₀]
            simp
          rw [this, h2] at hu
          exact hu.2
        have hWv : (∑ i : Fin (k + 1), min (u.val i) (v.val i) * i.val) + j₀.val = k + 1 := by
          have : ∑ i : Fin (k + 1), v.val i * i.val =
              (∑ i : Fin (k + 1), min (u.val i) (v.val i) * i.val) +
              (∑ i : Fin (k + 1), (v.val i - min (u.val i) (v.val i)) * i.val) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [← Nat.add_mul, Nat.add_sub_of_le (min_le_right _ _)]
          have h2 : ∑ i : Fin (k + 1), (v.val i - min (u.val i) (v.val i)) * i.val = j₀.val := by
            simp_rw [hj₀]
            simp
          rw [this, h2] at hv
          exact hv.2
        have hij : i₀ = j₀ := Fin.ext (by omega)
        apply Subtype.ext
        funext i
        have h1 := hi₀ i
        have h2 := hj₀ i
        rw [hij] at h1
        have hle1 : min (u.val i) (v.val i) ≤ u.val i := min_le_left _ _
        have hle2 : min (u.val i) (v.val i) ≤ v.val i := min_le_right _ _
        omega
    have hreach_eq : ∀ u v : {z : Fin (k + 1) → ℕ // Finset.univ.sum (fun i => z i * generators i) = n},
        Relation.ReflTransGen
          (fun (u v : {z : Fin (k + 1) → ℕ // Finset.univ.sum (fun i => z i * generators i) = n}) =>
            max (Finset.univ.sum (fun i => u.val i - min (u.val i) (v.val i)))
                (Finset.univ.sum (fun i => v.val i - min (u.val i) (v.val i))) ≤ B) u v → u = v := by
      intro u v hrel
      induction hrel with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (hstep_eq _ _ hstep)
    have heq := hreach_eq ⟨z₁_fun, hz₁_fac⟩ ⟨z₂_fun, hz₂_fac⟩ (hB ⟨z₁_fun, hz₁_fac⟩ ⟨z₂_fun, hz₂_fac⟩)
    have hval := congrArg (fun x => x.val ⟨1, by omega⟩) heq
    simp only [z₁_fun, z₂_fun] at hval
    have h1k : (1 : ℕ) ≠ k := by omega
    have h1km : (1 : ℕ) ≠ k - 1 := by omega
    simp [h1k, h1km] at hval
