module

public import CoreLean.RetainedLandauBoxStencil
public import CoreLean.RetainedLandauBoxAuxiliary

@[expose] public section

/-! Plaquette and current regularity of the extension used in the box gauge. -/

namespace CoreLean.RetainedGauge

open Set Lattices SeqDom SequenceAverages RelativeAverage LatticePaths LatticeKappa
open SupportCont PairConcrete SFBounds RegularAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "FineN" => SequenceAverages.N0

theorem CoverGridBox.fineSites_mono_margin (B : CoverGridBox) (width : ℕ) {a b : ℕ} (h : a ≤ b) :
    B.fineSites width a ⊆ B.fineSites width b := by
  intro x hx μ
  have hl := (hx μ).1
  have hu := (hx μ).2
  exact ⟨by omega, by omega⟩

/-- A one-step neighbour in the fine torus lifts to the corresponding fine neighbour
in the box, when all the torus neighbours admit lifts in the box. -/
theorem CoverGridBox.cover_neighbour_inside (B : CoverGridBox) (width margin n : ℕ) [NeZero n]
    (hInj : Set.InjOn (reduceCover n) (B.fineSites width (margin + 1)))
    (x : CoverSite) (hx : x ∈ B.fineSites width margin)
    (hLift : ∀ z, Blocks.dinf z (reduceCover n x) ≤ 1 →
      ∃ q ∈ B.fineSites width margin, reduceCover n q = z)
    (d : CoverSite) (hd : ∀ ν, |d ν| ≤ 1) : x + d ∈ B.fineSites width margin := by
  have hWide : x + d ∈ B.fineSites width (margin + 1) := by
    intro μ
    have hl := (hx μ).1
    have hu := (hx μ).2
    have h := abs_le.mp (hd μ)
    change _ ≤ x μ + d μ ∧ x μ + d μ ≤ _
    omega
  have hNear : Blocks.dinf (reduceCover n (x + d)) (reduceCover n x) ≤ 1 := by
    rw [reduceCover_add]
    refine Finset.sup_le fun μ _ => ?_
    change Blocks.cd (reduceCover n x μ + reduceCover n d μ - reduceCover n x μ) ≤ 1
    rw [add_sub_cancel_left]
    exact (Blocks.cd_intCast_le (d μ)).trans (by have := abs_le.mp (hd μ); omega)
  obtain ⟨q, hq, hEq⟩ := hLift _ hNear
  rw [← hInj (B.fineSites_mono_margin width (Nat.le_succ _) hq) hWide hEq]
  exact hq

theorem coverUnit_pair_abs_le_one (ν μ : Fin 4) (hνμ : ν ≠ μ) (s t : ℤ)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) : ∀ i, |(s • coverUnit ν + t • coverUnit μ) i| ≤ 1 := by
  intro i
  by_cases h : i = ν
  · subst i
    simpa [coverUnit, Pi.single_apply, hνμ] using hs
  · by_cases h' : i = μ
    · subst i
      simpa [coverUnit, Pi.single_apply, h] using ht
    · simp [coverUnit, Pi.single_apply, h, h']

theorem CoverPlaqIn.swap {P : Set CoverSite} {ν μ : Fin 4} {x : CoverSite}
    (h : CoverPlaqIn P ν μ x) : CoverPlaqIn P μ ν x := by
  refine ⟨h.1, h.2.2.1, h.2.1, ?_⟩
  rw [show x + coverUnit μ + coverUnit ν = x + coverUnit ν + coverUnit μ by abel]
  exact h.2.2.2

theorem coverPlaquettes_of_neighbourhood {P : Set CoverSite} (x : CoverSite)
    (hNear : ∀ d : CoverSite, (∀ i, |d i| ≤ 1) → x + d ∈ P)
    (ν μ : Fin 4) (hνμ : ν ≠ μ) :
    CoverPlaqIn P ν μ x ∧ CoverPlaqIn P ν μ (x - coverUnit ν) := by
  have h (s t : ℤ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) : x + s • coverUnit ν + t • coverUnit μ ∈ P := by
    rw [add_assoc]
    exact hNear _ (coverUnit_pair_abs_le_one ν μ hνμ s t hs ht)
  have h₀ : x ∈ P := by simpa using h 0 0 (by norm_num) (by norm_num)
  have hν : x + coverUnit ν ∈ P := by simpa using h 1 0 (by norm_num) (by norm_num)
  have hμ : x + coverUnit μ ∈ P := by simpa using h 0 1 (by norm_num) (by norm_num)
  have hνμ' : x + coverUnit ν + coverUnit μ ∈ P := by simpa using h 1 1 (by norm_num) (by norm_num)
  have hν' : x - coverUnit ν ∈ P := by simpa [sub_eq_add_neg] using h (-1) 0 (by norm_num) (by norm_num)
  have hνμ'' : x - coverUnit ν + coverUnit μ ∈ P := by
    simpa [sub_eq_add_neg] using h (-1) 1 (by norm_num) (by norm_num)
  exact ⟨⟨h₀, hν, hμ, hνμ'⟩, ⟨hν', by simpa only [sub_add_cancel] using h₀, hνμ'',
    by simpa only [sub_add_cancel] using hμ⟩⟩

/-- The extension and the torus transform agree on the four bonds of a plaquette
inside the enlarged rectangle. -/
theorem gaugedCoverExtension_bondsAgree {n : ℕ} [NeZero n] (P : Set CoverSite)
    (U : Fin 4 → CoverSite → GLN) (w : Site n → GLN) (ν μ : Fin 4) (x : CoverSite)
    (hx : CoverPlaqIn P ν μ x) :
    BondsAgree (gaugedCoverExtension P U w) ((coverFieldOnTorus n P U).gauge w) ν μ (reduceCover n x) := by
  have h (d : Fin 4) (z : CoverSite) (hz : z ∈ P) (hz' : z + coverUnit d ∈ P) :
      gaugedCoverExtension P U w d (reduceCover n z) = (coverFieldOnTorus n P U).gauge w d (reduceCover n z) := by
    have H : ∃ x ∈ P, x + coverUnit d ∈ P ∧ reduceCover n x = reduceCover n z := ⟨z, hz, hz', rfl⟩
    rw [gaugedCoverExtension, ite_eq_left H]
  have hFlip : x + coverUnit μ + coverUnit ν ∈ P := hx.swap.2.2.2
  refine ⟨h ν x hx.1 hx.2.1, ?_, ?_, h μ x hx.1 hx.2.2.1⟩
  · rw [← reduceCover_step]
    exact h μ _ hx.2.1 hx.2.2.2
  · rw [← reduceCover_step]
    exact h ν _ hx.2.2.1 hFlip

/-- A global link norm supplies the scale-zero plaquette and current bounds for
the identity extension, including all boundary plaquettes. -/
theorem global_regular_of_link_bounds {n : ℕ} [NeZero n] (G : GaugeGroup N) (hG : G.LieInput)
    (W : Config N n) (hW : IsGField G W) (a : ℂ) (δ : ℝ)
    (hδ : ∀ μ x, hs ((W μ x : Mat) - 1) ≤ δ) :
    (∀ μ ν x, hs ((plaq W μ ν x : Mat) - 1) ≤ 4 * δ) ∧
    (∀ μ x, ‖current a hG W μ x‖ ≤ 24 * N * δ / ‖a‖ ^ 3) := by
  have hU : W.IsGaugeField := fun μ x => G.unitary _ (hW μ x)
  have hPla (μ ν : Fin 4) (x : Site n) : hs ((plaq W μ ν x : Mat) - 1) ≤ 4 * δ := by
    have H := hs_plaq_sub_le W oneC μ ν x (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> exact hU _ _) (by
      intro v hv
      simp only [oneC, List.mem_cons, List.not_mem_nil, or_false, or_self] at hv
      subst v
      exact G.unitary _ G.carrier.one_mem)
    simp only [LevelsBridge.plaq_oneC, Units.val_one, oneC] at H
    linarith only [H, hδ μ x, hδ ν (x + unit n μ), hδ μ (x + unit n ν), hδ ν x]
  refine ⟨hPla, fun μ x => ?_⟩
  have H := opNorm_current_le a hG W μ x (fun ν _ => hU _ _) (fun ν _ =>
    ⟨plaq_mem_unitary hU ν μ x, plaq_mem_unitary hU ν μ _⟩)
    (fun ν _ => ⟨hPla ν μ x, hPla ν μ _⟩)
  convert H using 1 <;> ring
-- The finite neighbourhood gives all six local plaquettes of the current at once.
/-- Interior plaquettes and currents retain their original box-scale bounds after
gauge transformation and extension, while the global link bound handles scale zero. -/
theorem gaugedCoverExtension_regular (S : SeqDom) (G : GaugeGroup N) (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (B : CoverGridBox) (width margin active target : ℕ)
    (hTarget : active ≤ target)
    (hEmpty : ∀ n, active < n → S.Ω n = ∅)
    (hInj : Set.InjOn (reduceCover (FineN S)) (B.fineSites width (margin + 1)))
    (hRoom : ∀ y z : Site (FineN S), S.ef y ∈ S.Ω 1 → Blocks.dinf z y ≤ 1 →
      ∃ x ∈ B.fineSites width margin, reduceCover (FineN S) x = z)
    (U : Fin 4 → CoverSite → GLN) (w : Site (FineN S) → GLN) (hw : ∀ x, w x ∈ G.carrier)
    (α δ C : ℝ) (hα : 0 ≤ α) (hαC : α ≤ C) (hδP : 4 * δ ≤ C) (hδJ : 24 * N * δ ≤ C) :
    let P := B.fineSites width margin
    let a := sp S.L S.k target
    let W := gaugedCoverExtension P U w
    (∀ μ x, x ∈ P → x + coverUnit μ ∈ P → U μ x ∈ G.carrier) →
    (∀ μ ν x, μ ≠ ν → CoverPlaqIn P μ ν x →
      hs ((coverPlaquette U μ ν x : Mat) - 1) ≤ α * (a0 S / a) ^ 2) →
    (∀ μ x, x ∈ P → x + coverUnit μ ∈ P →
      (∀ ν, ν ≠ μ → CoverPlaqIn P μ ν x ∧ CoverPlaqIn P μ ν (x - coverUnit ν)) →
      ‖coverCurrent hG (a0 S) U μ x‖ ≤ α / a ^ 3) →
    (∀ μ y, hs ((W μ y : Mat) - 1) ≤ δ) → RegularField S hG W C := by
  intro P a W hUG hUP hUJ hWδ
  have hW := gaugedCoverExtension_mem P U G hUG w hw
  have hP : Set.InjOn (reduceCover (FineN S)) P :=
    hInj.mono (B.fineSites_mono_margin width (Nat.le_succ _))
  have hLocal {n : ℕ} (hn : 1 ≤ n) (y : Site (FineN S)) (hy : S.ef y ∈ S.Ω n) :
      ∃ x ∈ P, reduceCover (FineN S) x = y ∧ ∀ d : CoverSite, (∀ i, |d i| ≤ 1) → x + d ∈ P := by
    have hy₁ := S.Ω_anti hn hy
    obtain ⟨x, hx, hxy⟩ := hRoom y y hy₁ (by simp [Blocks.dinf, Blocks.cd])
    refine ⟨x, hx, hxy, B.cover_neighbour_inside width margin (FineN S) hInj x hx ?_⟩
    rw [hxy]
    exact fun z hz => hRoom y z hy₁ hz
  have hScale {n : ℕ} (y : Site (FineN S)) (hy : S.ef y ∈ S.Ω n) : sp S.L S.k n ≤ a := by
    have hn : n ≤ active := by
      by_contra! h
      rw [hEmpty n h] at hy
      exact hy
    exact S.sp_mono (hn.trans hTarget)
  have hGlobal := global_regular_of_link_bounds G hG W hW (aC S) δ hWδ
  refine ⟨hW, ?_⟩
  intro n hn
  rcases n with _ | n
  · have hsp : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    have haC : ‖aC S‖ = a0 S := by rw [aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
    refine ⟨fun μ ν x _ _ => (hGlobal.1 μ ν x).trans ?_, fun μ x _ _ => ?_⟩
    · rw [hsp, div_self (a0_pos S).ne', one_pow, mul_one]
      exact hδP
    · rw [hsp]
      rw [haC] at hGlobal
      exact (hGlobal.2 μ x).trans (div_le_div_of_nonneg_right hδJ (pow_nonneg (a0_pos S).le _))
  · refine ⟨?_, ?_⟩
    · intro μ ν y hμν hy
      have hScale' := hScale y hy.1
      obtain ⟨x, hx, rfl, hNear⟩ := hLocal (by omega) y hy.1
      have hpc := (coverPlaquettes_of_neighbourhood x hNear μ ν hμν).1
      let T := coverFieldOnTorus (FineN S) P U
      have hAgree : BondsAgree W (T.gauge w) μ ν (reduceCover (FineN S) x) :=
        gaugedCoverExtension_bondsAgree P U w μ ν x hpc
      have hpl : plaq W μ ν (reduceCover (FineN S) x) = plaq (T.gauge w) μ ν (reduceCover (FineN S) x) := by
        rw [plaq_eq W, plaq_eq (T.gauge w), hAgree.1, hAgree.2.1, hAgree.2.2.1, hAgree.2.2.2]
      rw [hpl, plaq_gauge, show plaq T μ ν (reduceCover (FineN S) x) = coverPlaquette U μ ν x from
        coverFieldOnTorus_plaquette P U hP μ ν hpc]
      change hs (Ad (w (reduceCover (FineN S) x)) (coverPlaquette U μ ν x : Mat) - 1) ≤ _
      rw [Ad_sub_one, GaugeGroup.hs_Ad (hw _)]
      refine (hUP μ ν x hμν hpc).trans ?_
      have hPos : 0 < sp S.L S.k (n + 1) := Lattices.sp_pos S.Lpos _
      have ha : 0 < a := Lattices.sp_pos S.Lpos _
      have hRatio : a0 S / a ≤ a0 S / sp S.L S.k (n + 1) :=
        div_le_div_of_nonneg_left (a0_pos S).le hPos hScale'
      have hNonneg := div_nonneg (a0_pos S).le ha.le
      exact mul_le_mul hαC (pow_le_pow_left₀ hNonneg hRatio _) (pow_nonneg hNonneg _) (hα.trans hαC)
    · intro μ y hy _
      have hScale' := hScale y hy
      obtain ⟨x, hx, rfl, hNear⟩ := hLocal (by omega) y hy
      have hSix (ν : Fin 4) (hν : ν ≠ μ) := coverPlaquettes_of_neighbourhood x hNear ν μ hν
      let T := coverFieldOnTorus (FineN S) P U
      have hAgree : Six (BondsAgree W (T.gauge w)) μ (reduceCover (FineN S) x) := by
        intro ν hν
        refine ⟨gaugedCoverExtension_bondsAgree P U w ν μ x (hSix ν hν).1, ?_⟩
        rw [← reduceCover_unit, ← reduceCover_sub]
        exact gaugedCoverExtension_bondsAgree P U w ν μ (x - coverUnit ν) (hSix ν hν).2
      rw [current_local (aC S) hG W (T.gauge w) μ _ hAgree,
        gauge_current_covariance hG hComplex (aC S) T w hw]
      change ‖Ad (w (reduceCover (FineN S) x)) (current (aC S) hG T μ (reduceCover (FineN S) x))‖ ≤ _
      rw [GaugeGroup.opNorm_Ad (hw _), show current (aC S) hG T μ (reduceCover (FineN S) x) =
        coverCurrent hG (a0 S) U μ x from coverFieldOnTorus_current hG (a0 S) P U hP μ x hSix]
      have hx' : x + coverUnit μ ∈ P := hNear _ (by intro i; simp [coverUnit, Pi.single_apply]; split_ifs <;> norm_num)
      refine (hUJ μ x hx hx' fun ν hν => ⟨(hSix ν hν).1.swap, (hSix ν hν).2.swap⟩).trans ?_
      have hPos : 0 < sp S.L S.k (n + 1) := Lattices.sp_pos S.Lpos _
      calc
        α / a ^ 3 ≤ α / (sp S.L S.k (n + 1)) ^ 3 :=
          div_le_div_of_nonneg_left hα (pow_pos hPos _) (pow_le_pow_left₀ hPos.le hScale' _)
        _ ≤ C / (sp S.L S.k (n + 1)) ^ 3 := div_le_div_of_nonneg_right hαC (pow_nonneg hPos.le _)

end

end CoreLean.RetainedGauge
