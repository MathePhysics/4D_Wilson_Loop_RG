module

public import CoreLean.WilsonLoop.Core.CentralBondClose
public import CoreLean.WilsonLoop.Core.CoarseAverage

@[expose] public section

/-!
# The mean transports of two fields which are close on a block

Core, `eq:old-tests-transports` in the proof of `lem:old-tests`(i), which uses `lem:moved-transports`(ii), (iii).  If two gauge fields on `T^{(n)}` are within `t` of one another at the bonds of a block
of `T^{(n+1)}`, and the plaquettes of one of them are small on the block and on a neighbouring block, then their mean transports in the block are within `K t` of one another.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks LatticePaths RegularAverages RelativeAverage AverageHolo BlockHolonomies GaugeGroup Scales

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The mean transports of two fields which are close on a block are close** (Core, `eq:old-tests-transports`): for a bond `b` of `T^{(n+1)}` and the points of the block of its first end. -/
theorem exists_norm_mean_transport_sub_le (hG : G.LieInput) (hcx : G.carrier ≤ G.complexified) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (b : Fin 4 × Site (S.cellNum (n + 1))) {V V' : GField G (S.cellNum n)} {a t : ℝ},
      0 ≤ a → a ≤ c → 0 ≤ t → t ≤ c →
      (∀ p : Site (S.cellNum n) × Fin 4 × Fin 4, DomainSeq.plaqCornerSites n (Nat.le_of_succ_le hn) p ⊆ S.bondCells hn b → (plaqDev V' p : ℝ) ≤ a) →
      ∀ z : Site (S.cellNum n), CubeGrid.parent (S.cells n (Nat.le_of_succ_le hn)) (S.cells (n + 1) hn) z = b.2 →
      (∀ ρ w, CubeGrid.parent (S.cells n (Nat.le_of_succ_le hn)) (S.cells (n + 1) hn) w = b.2 → CubeGrid.parent (S.cells n (Nat.le_of_succ_le hn)) (S.cells (n + 1) hn) (w + unit _ ρ) = b.2 →
        ‖((V ρ w : GLN) : Mat) - (V' ρ w : GLN)‖ ≤ t) →
      ‖(((TransportRule.mean S hr hG).transport n hn V z : GLN) : Mat) - ((TransportRule.mean S hr hG).transport n hn V' z : GLN)‖ ≤ K * t := by
  classical
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun {S} hS => absurd ⟨hS ▸ S.three_le_L, hS ▸ S.odd_L⟩ hL⟩
  obtain ⟨hL3, hLo⟩ := hL
  choose c₂ C₂ hc₂ hC₂ H₂ using fun μ : Fin 4 => RelativeAverage.exists_trans_moveC G G.isClosed_mats hG hcx ((L - 1) / 2) μ
  set c₃ : ℝ := Finset.univ.inf' Finset.univ_nonempty c₂ with hc₃
  set C₃ : ℝ := Finset.univ.sup' Finset.univ_nonempty C₂ with hC₃
  have hc₃0 : 0 < c₃ := (Finset.lt_inf'_iff _).2 fun μ _ => hc₂ μ
  have hc₃l : ∀ μ, c₃ ≤ c₂ μ := fun μ => Finset.inf'_le _ (Finset.mem_univ μ)
  have hC₃l : ∀ μ, C₂ μ ≤ C₃ := fun μ => Finset.le_sup' _ (Finset.mem_univ μ)
  have hC₃0 : 0 < C₃ := (hC₂ 0).trans_le (hC₃l 0)
  have hrm := meanRadiusOf_pos hr.pos
  set D : ℝ := Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * 5) + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨min (min r (c₃ / 4)) (meanRadiusOf r / D), C₃ * 2, lt_min (lt_min hr.pos (by positivity)) (by positivity), by positivity, ?_⟩
  rintro S hSL n hn ⟨μ, y₁⟩ V V' a t ha hac ht htc hP z hz hdiff
  subst hSL
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have ha₂ : a ≤ c₃ / 4 := hac.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha₄ := hac.trans (min_le_right _ _)
  have htr : t ≤ r := htc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht₂ : t ≤ c₃ / 4 := htc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht₄ := htc.trans (min_le_right _ _)
  set W := S.bondCells hn (μ, y₁) with hW
  -- the move of `V'` to `V` on the block
  set P : Fin 4 → Site (S.cellNum n) → Prop := fun ρ w =>
    CubeGrid.parent (S.cells n hnk) (S.cells (n + 1) hn) w = y₁ ∧ CubeGrid.parent (S.cells n hnk) (S.cells (n + 1) hn) (w + unit _ ρ) = y₁ with hPdef
  set V₁ : GField G (S.cellNum n) := fun ρ w => if P ρ w then V ρ w else V' ρ w with hV₁
  have hV₁d : ∀ ρ w, ‖((V₁ ρ w : GLN) : Mat) - (V' ρ w : GLN)‖ ≤ t := fun ρ w => by
    by_cases h : P ρ w
    · rw [show V₁ ρ w = V ρ w from ite_eq_left h]; exact hdiff ρ w h.1 h.2
    · rw [show V₁ ρ w = V' ρ w from ite_eq_right h, sub_self, norm_zero]; exact ht
  have hgr : ∀ ρ w, ‖(((V₁ ρ w * (V' ρ w)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ t := fun ρ w => (norm_coe_mul_inv_sub_one _ _).trans_le (hV₁d ρ w)
  set A : Fin 4 → Site (S.cellNum n) → Mat := fun ρ w => (1 / Complex.I : ℂ) • LogM (((V₁ ρ w * (V' ρ w)⁻¹ : G.carrier) : GLN) : Mat) with hA
  have hAl : ∀ ρ w, A ρ w ∈ G.lieC := fun ρ w => GaugeGroup.lie_subset_lieC (hr.smul_logM_mem_lie (V₁ ρ w * (V' ρ w)⁻¹).2 ((hgr ρ w).trans htr))
  have hAn : ‖A‖ ≤ 2 * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ρ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_
    refine (hr.norm_smul_logM_le (V₁ ρ w * (V' ρ w)⁻¹).2 ((hgr ρ w).trans htr)).trans ?_
    exact mul_le_mul (by linarith only [Real.pi_le_four]) (hgr ρ w) (norm_nonneg _) (by norm_num)
  have hmove : moveC V'.toConfig A = V₁.toConfig := by
    funext ρ w
    have h3 : expU (Complex.I • A ρ w) = ((V₁ ρ w * (V' ρ w)⁻¹ : G.carrier) : GLN) := Units.ext (by
      rw [expU_val, hA, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM (((hgr ρ w).trans htr).trans_lt hr.lt_one)])
    show expU (Complex.I • A ρ w) * (V' ρ w : GLN) = (V₁ ρ w : GLN)
    rw [h3]; simp
  -- the box of the bond
  have e : S.L * S.cellNum (n + 1) = S.cellNum n := S.L_mul_cellNum_succ (by omega)
  set y₀ : Site (S.cellNum n) := (scaleSite S.L y₁).cast e with hy₀
  have hh2 : S.L / 2 = (S.L - 1) / 2 := by obtain ⟨m, hm⟩ := hLo; omega
  have hh3 : 2 * ((S.L - 1) / 2) + 1 = S.L := by obtain ⟨m, hm⟩ := hLo; omega
  have hn2 : 2 * S.L + 2 ≤ S.L * S.cellNum (n + 1) := S.two_mul_L_add_two_le hn
  have hbox : boxR y₀ (loD ((S.L - 1) / 2)) (hiD ((S.L - 1) / 2) μ μ) ⊆ Site.cast e.symm ⁻¹' {w | blockPair S.L μ y₁ w} := by
    rintro _ ⟨m, hm, rfl⟩
    show blockPair S.L μ y₁ _
    rw [hy₀, ← Site.cast_ofs, Site.cast_cast, Site.cast_rfl]
    unfold blockPair
    rw [hh2]
    by_cases h1 : m μ ≤ (((S.L - 1) / 2 : ℕ) : ℤ)
    · refine Or.inl (AxialReference.bm_ofs (by omega) fun σ => ?_)
      have h2 := hm σ
      simp only [loD, hiD, or_self] at h2
      by_cases hσ : σ = μ
      · subst hσ; exact ⟨h2.1, h1⟩
      · rw [ite_eq_right hσ] at h2; exact h2
    · refine Or.inr (AxialReference.bp_ofs (by omega) fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩)
      · have h2 := hm σ
        simp only [loD, hiD, or_self] at h2
        rw [ite_eq_right hσ] at h2; exact h2
      · subst hσ
        have h2 := hm σ
        simp only [loD, hiD, or_self, if_true] at h2
        constructor <;> omega
  have hbW : ∀ {w : Site (S.cellNum n)}, blockPair S.L μ y₁ (w.cast e.symm) → (S.cells n hnk).centre w ∈ W := fun {w} hw =>
    centre_mem_of_blockPair (S.isUnion_bondCells hn (μ, y₁)) (c := (μ, y₁)) (Scales.mem_bondsWithin.2 ⟨S.centre_mem_bondCells_left hn _, S.centre_mem_bondCells_right hn _⟩) hw
  have hVP : ∀ μ' ν' w, PlaqIn (boxR y₀ (loD ((S.L - 1) / 2)) (hiD ((S.L - 1) / 2) μ μ)) μ' ν' w → (plaqDev V' (w, μ', ν') : ℝ) ≤ a := fun μ' ν' w hw => hP (w, μ', ν') (by
    simp only [DomainSeq.plaqCornerSites, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hbW (hbox hw.1), hbW (hbox hw.2.1), hbW (hbox hw.2.2.1), hbW (hbox hw.2.2.2)⟩)
  have hn4 : 4 * ((S.L - 1) / 2) + 4 ≤ S.cellNum n := by rw [← e]; omega
  have hβ : S.blockCentre n hn z = ofs y₀ (RelativeAverage.endW ((S.L - 1) / 2) μ false) := by
    rw [S.blockCentre_eq_cast_scaleSite hn z, hz]
    exact (LatticePaths.ofs_zero _).symm
  have key := (H₂ μ V'.toConfig (fun ρ x => (V' ρ x).2) hn4 y₀ (fun μ' ν' w hw => (hVP μ' ν' w hw).trans (by linarith only [ha₂, hc₃l μ, hc₃0])) A hAl
    ((hAn.trans_lt (by linarith only [ht₂, hc₃0])).trans_le (hc₃l μ)) false _ hβ).2 (S.blockPt hn z)
  rw [hmove] at key
  -- both fields lie in the domain of the mean
  have hzW : (S.cells (n + 1) hn).sites (CubeGrid.parent (S.cells n hnk) (S.cells (n + 1) hn) z) ⊆ W := fun w hw => by
    rw [hz] at hw
    exact Scales.mem_bondCells.2 (Or.inl (CubeGrid.mem_sites.1 hw))
  have hdom : ∀ {F : GField G (S.cellNum n)}, (∀ p : Site (S.cellNum n) × Fin 4 × Fin 4, DomainSeq.plaqCornerSites n hnk p ⊆ W → (plaqDev F p : ℝ) ≤ a + 4 * t) →
      S.MeanDomain hn (meanRadiusOf r) F.toConfig z := fun {F} hF => by
    refine S.meanDomain_of_plaqBoundHS hn (GField.isGaugeField_toConfig F) (S.plaqBoundHS_regB_blockCentre_of_plaqDev_le hn hzW hF) (by positivity) ?_
      ((meanRadiusOf_le_inv_1024 r).trans (by norm_num))
    have h1 := (le_div_iff₀ hD0).1 ha₄
    have h3 := (le_div_iff₀ hD0).1 ht₄
    have h2 : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (a + 4 * t)) = (a * (D - 1) + 4 * (t * (D - 1))) / 5 := by rw [hD]; ring
    rw [h2]
    linarith only [h1, h3, ha, ht]
  have hd' := hdom (F := V') fun p hp => (hP p hp).trans (by linarith only [ht])
  have hd₁ := hdom (F := V₁) fun p hp => (plaqDev_le_add_four_mul (V := V') fun σ w _ _ => hV₁d σ w).trans (add_le_add_left (hP p hp) _)
  have hcg : (TransportRule.mean S hr hG).transport n hn V z = (TransportRule.mean S hr hG).transport n hn V₁ z :=
    (TransportRule.mean S hr hG).transport_congr n hn V V₁ z ((S.eqOnBlock_iff hn).2 fun ρ w h1 h2 => (ite_eq_left ⟨h1.trans hz, h2.trans hz⟩).symm)
  rw [hcg, TransportRule.mean_transport_of_meanDomain hr hG hn hd₁, TransportRule.mean_transport_of_meanDomain hr hG hn hd']
  exact key.2.trans ((mul_le_mul (hC₃l μ) hAn (norm_nonneg _) hC₃0.le).trans_eq (mul_assoc _ _ _).symm)

end WilsonLoop

end CoreLean

end
