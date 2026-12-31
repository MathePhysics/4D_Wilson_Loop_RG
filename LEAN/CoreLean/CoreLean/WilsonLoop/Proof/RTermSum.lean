module

public import CoreLean.WilsonLoop.Core.RTermPoint
public import CoreLean.WilsonLoop.Core.StepClass
public import CoreLean.WilsonLoop.Proof.SecondFamilySum

/-!
# The `𝐑`-terms of a density in the layers of a component

Core (`BALABAN_CORE.tex`), `prop:lower-scale-chain`, "The `𝐑`-terms", and `prop:lumped-real`, "The terms attached to `Z`": at a real field `U` which is regular inside a set `Y`, the terms
`𝐑^{(j)}(X, U) - 𝐑^{(j)}(X, id)` with a cube in the layers of a set `Y₀` are together at most `∑_i N_i(Y₀) ∑_{j ≤ i} B ĝ_j^{-2} ϱ_j`.  This is the part of `𝖤_n` with the constants `ϱ_j`
(`CoreTerm.cellCost`).

* `StepFrame.exists_norm_sum_rFamily_le`: the bound for the families of a frame of the construction.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators _root_.CoreLean.RetainedGauge _root_.CoreLean.RetainedVariational PairConcrete RetainedSmallField RetainedUnit WalkFamilies
  _root_.CoreLean.Blocks Cubes CubeGrid Label

variable {N : ℕ} {G : GaugeGroup N}

/-- **The `𝐑`-terms of a density in the layers of a set** (Core `prop:lower-scale-chain`, "The `𝐑`-terms"; `prop:lumped-real`): beyond a block size there are `ᾱ > 0` and a number `B` such that for a
frame of the construction with the radii `ρ_{0,j} ≥ c_r ĝ_j` and a field `U` which is regular inside `Y` with the constant `ᾱ`, the `𝐑`-terms at the scales `j ≤ n` of domains with a marked cube in
the layers of `Y₀`, at a distance of at least `Ma_{n-1}` from the complement of `Y`, are together at most `∑_i N_i(Y₀) ∑_{j ≤ i} B ĝ_j^{-2} ϱ_j`. -/
theorem StepFrame.exists_norm_sum_rFamily_le [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) :
    ∃ m₀ : ℕ, ∀ eM : ℕ, m₀ ≤ eM → ∀ CJ cρ cr : ℝ, 0 < CJ → 0 < cρ → cρ ≤ 1 → 0 < cr → ∃ ᾱ B : ℝ, 0 < ᾱ ∧ 0 ≤ B ∧
      ∀ C : CubeSystem, C.L = L → C.eM = eM → ∀ Φ : StepFrame C G, Φ.HasClass → kappaC + 1 ≤ Φ.c.κ → Φ.ρ.CJ = CJ → Φ.ρ.c = cρ → (∀ i, 0 < Φ.ρ.ρ₀ i) → Monotone Φ.ρ.ρ₀ →
        ∀ {n : ℕ} (t : CoreTerm C G n), (∀ i ≤ n, cr * Φ.s.ĝ i ≤ Φ.ρ.ρ₀ i ∧ 0 < Φ.s.ĝ i ∧ Φ.s.ĝ i ≤ 1) →
        ∀ (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)), (∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)) →
      ∀ {Y Y₀ : Finset (Site C.size)} {U : GField G C.size}, t.label.IsRegularInside Φ.c.hG Y ᾱ U →
      ∀ {s : ∀ j : Fin n, Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx)} {b : ∀ j : Fin n, Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx → (C.pi (j + 1) (t.label.succ_le_k j)).Idx},
        (∀ j : Fin n, ∀ X ∈ s j, X ∈ Cubes.domains (C.pi (j + 1) (t.label.succ_le_k j)).num ∧ b j X ∈ X ∧ (j : ℕ) + 1 ≤ t.label.cellLayer (t.label.succ_le_k j) (b j X) ∧
          (C.pi (j + 1) (t.label.succ_le_k j)).sites (b j X) ⊆ Y₀) →
        (∀ j : Fin n, (j : ℕ) + 3 ≤ n → ∀ X ∈ s j, ∀ y ∉ Y, C.M * C.L ^ (n - 1) ≤ dinf ((C.pi (j + 1) (t.label.succ_le_k j)).centre (b j X)) y) →
        (∀ j : Fin n, ∀ X ∈ s j, PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ U.toConfig ∈ (Rf (j + 1) (t.label.succ_le_k j)).domain X ∧
          PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ 1 ∈ (Rf (j + 1) (t.label.succ_le_k j)).domain X) →
        ‖∑ j : Fin n, ∑ X ∈ s j, (Rf (j + 1) (t.label.succ_le_k j) X (PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ U.toConfig) -
            Rf (j + 1) (t.label.succ_le_k j) X (PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ 1))‖ ≤
          ∑ i : Fin n, (∑ j : Fin n with j ≤ i, B * ((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.ϱ (j + 1))) * (t.layerCount (i + 1) (t.label.succ_le_k i) Y₀ : ℝ) := by
  classical
  obtain ⟨m₀, c, Bt, hc, hBt, H⟩ := exists_norm_sum_rTerm_le (N := N) hG (AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier) hsimple hL
  refine ⟨max m₀ 1, fun eM hm CJ cρ cr hCJ hcρ hcρ1 hcr => ?_⟩
  obtain ⟨hm0, hm1⟩ := max_le_iff.1 hm
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hM0 : 0 < (L : ℝ) ^ eM := pow_pos hL0 _
  have hD7 : 0 ≤ 24 * Real.exp 1 * PolymerGrid.D7 := by rw [PolymerGrid.D7_eq]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ 31 * Real.sqrt N * (L : ℝ) ^ 3 * CJ / (cρ * cr) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨F, hF⟩ : ∃ F, F = finerConst K (2 ^ 22 * (L : ℝ) ^ eM) (1 / 64) ((L : ℝ) ^ eM / 2) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ finerConst_nonneg
  obtain ⟨ᾱ, hᾱ, hᾱc, hᾱT, hᾱ1⟩ := exists_regularity_le hM0 hc hBt
  refine ⟨ᾱ, (L : ℝ) ^ 8 * (2 + F) * (24 * Real.exp 1 * PolymerGrid.D7), hᾱ, by positivity, ?_⟩
  intro C hCL hCe Φ hcl hκ hΦJ hΦc h0 hmono n t hnum Rf hRf Y Y₀ U hU s b hs hY hmem
  subst hCL
  have hCM : ((C.M : ℕ) : ℝ) = (C.L : ℝ) ^ eM := by
    rw [CubeSystem.M, hCe]
    exact Nat.cast_pow _ _
  have hM1 : (1 : ℝ) ≤ (C.M : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ C.L_pos)
  have ha : ∀ j : Fin n, 0 ≤ (C.L : ℝ) ^ 8 * (2 + F) * (24 * Real.exp 1 * PolymerGrid.D7) * ((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.ϱ (j + 1)) := fun j =>
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (hcl.ϱ_nonneg _))
  refine le_trans ?_ (t.sum_cubes_le ha (𝒮 := fun j => (s j).image (b j)) (Y := Y₀) fun j q hq => ?_)
  swap
  · obtain ⟨X, hX, rfl⟩ := mem_image.1 hq
    exact (hs j X hX).2.2
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [← sum_fiberwise_of_maps_to (fun X hX => mem_image_of_mem (b j) hX)]
  refine norm_sum_le_of_le _ fun q hq => ?_
  -- the domains of one cube
  obtain ⟨X₀, hX₀, hq0⟩ := mem_image.1 hq
  obtain ⟨-, -, h1, -⟩ := hs j X₀ hX₀
  rw [hq0] at h1
  have hYq : (j : ℕ) + 3 ≤ n → ∀ y ∉ Y, C.M * C.L ^ (n - 1) ≤ dinf ((C.pi (j + 1) (t.label.succ_le_k j)).centre q) y := fun h => hq0 ▸ hY j h X₀ hX₀
  have hRj := hRf (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.2
  have hϱ := hcl.ϱ_nonneg (j + 1)
  obtain ⟨g1, g2, g3⟩ := hnum (j + 1) j.2
  have hg1 : 1 ≤ (Φ.s.ĝ (j + 1) ^ 2)⁻¹ := (one_le_inv₀ (pow_pos g2 2)).2 (pow_le_one₀ g2.le g3)
  obtain ⟨i, hi⟩ : ∃ i, i = t.label.cellLayer (t.label.succ_le_k j) q := ⟨_, rfl⟩
  have hin : i ≤ n := hi ▸ t.label.topLayer_le _
  rw [← hi] at h1 ⊢
  -- the factor `M⁴`
  have hfin : ∀ {x : ℝ}, x ≤ (C.L : ℝ) ^ 8 * (2 + F) * (24 * Real.exp 1 * PolymerGrid.D7) * ((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.ϱ (j + 1)) * (((C.L : ℝ) ^ (i - ((j : ℕ) + 1)))⁻¹) ^ 4 →
      x ≤ (C.L : ℝ) ^ 8 * (2 + F) * (24 * Real.exp 1 * PolymerGrid.D7) * ((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.ϱ (j + 1)) * ((C.M : ℝ) ^ 4 * (((C.L : ℝ) ^ (i - ((j : ℕ) + 1)))⁻¹) ^ 4) := fun hx =>
    hx.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hM1) (ha j))
  refine hfin ?_
  by_cases hfar : (j : ℕ) + 4 ≤ i
  · obtain ⟨p, hp⟩ : ∃ p, i = p + 2 := ⟨i - 2, by omega⟩
    have hjp : (j : ℕ) + 1 < p := by omega
    have hpk : p + 1 ≤ C.k := (by omega : p + 1 ≤ n).trans t.label.ord_le
    obtain ⟨hpl, hcu⟩ := hU.regular_siteBox_centre hL (by omega) (hi ▸ hp) (hYq (by omega))
    have hw : (Φ.ρ.trivWeights C.L (j + 1)).Le N (K / Φ.s.ĝ (j + 1)) := by
      refine StepRadii.trivWeights_le (S := Φ.D₀.toSeqDom) hcl.valid (hΦc ▸ hcρ) (hΦc ▸ hcρ1) (mul_pos hcr g2) g1 (g1.trans (hmono (Nat.le_succ _))) (le_of_eq ?_)
      rw [hK, hΦJ, hΦc]
      show 2 ^ 31 * Real.sqrt N * (C.L : ℝ) ^ 3 * CJ / (cρ * (cr * Φ.s.ĝ (j + 1))) = _
      field_simp
    have h2 := H C rfl (Nat.pow_le_pow_right C.L_pos (hCe ▸ hm0)) (hCe ▸ hm1) Φ.D₀ hpk (by omega) (Nat.succ_pos j) hjp hϱ hκ hRj.bounded hRj.defined hcl.valid h0 (hΦc ▸ hcρ)
      (trivialRoot_mem_stepRoots _ Φ.c.hG le_rfl) (div_nonneg hK0 g2.le) hw hᾱ.le (hCM ▸ hᾱc) (U := U) (b := q) hpl hcu (T := 1 / 64) (by norm_num) (hCM ▸ hᾱT) hᾱ1 le_rfl
      (s := (s j).filter fun X => b j X = q) fun X hX => by
        obtain ⟨k1, k2⟩ := mem_filter.1 hX
        exact ⟨(hs j X k1).1, k2 ▸ (hs j X k1).2.1, (hmem j X k1).1⟩
    have hlam : finerLam Φ.D₀.toSeqDom = 2 ^ 22 * (C.L : ℝ) ^ eM := by rw [← hCe]; rfl
    have h3 := finerConst_div_le (K := K) (lam := 2 ^ 22 * (C.L : ℝ) ^ eM) (T := 1 / 64) (c := (C.L : ℝ) ^ eM / 2) g2 g3
    rw [← hF] at h3
    rw [hlam, hCM] at h2
    refine h2.trans ?_
    have h4 : (C.L : ℝ) ^ (i - ((j : ℕ) + 1)) = (C.L : ℝ) ^ (p - ((j : ℕ) + 1)) * (C.L : ℝ) ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [h4]
    have h5 : 0 < ((C.L : ℝ) ^ (p - ((j : ℕ) + 1))) ^ 4 := by positivity
    calc _ ≤ Φ.c.ϱ (j + 1) * (((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * (2 + F)) / ((C.L : ℝ) ^ (p - ((j : ℕ) + 1))) ^ 4) * (24 * Real.exp 1 * PolymerGrid.D7) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_left (by linarith only) (by positivity))) h5.le) hϱ) hD7
      _ = _ := by
          field_simp
  · -- the bound by the suprema
    have h2 := hRj.bounded.norm_sum_sub_trivial_le hκ hϱ (b := q) (s := (s j).filter fun X => b j X = q) (q := fun X => PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ U.toConfig)
      (q' := fun X => PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ 1) fun X hX => by
        obtain ⟨k1, k2⟩ := mem_filter.1 hX
        exact ⟨(hs j X k1).1, k2 ▸ (hs j X k1).2.1, (hmem j X k1).1, (hmem j X k1).2⟩
    refine h2.trans ?_
    have h3 : 1 ≤ (C.L : ℝ) ^ 8 * (((C.L : ℝ) ^ (i - ((j : ℕ) + 1)))⁻¹) ^ 4 := by
      rw [← inv_pow, ← pow_mul, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_right₀ hL1 (by omega)
    have h4 : 2 * Φ.c.ϱ (j + 1) * (24 * Real.exp 1 * PolymerGrid.D7) ≤ (2 + F) * (Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.ϱ (j + 1) * (24 * Real.exp 1 * PolymerGrid.D7) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hϱ) hD7
      have h5 := mul_le_mul (by linarith only [hF0] : (2 : ℝ) ≤ 2 + F) hg1 zero_le_one (by linarith only [hF0])
      linarith only [h5]
    refine h4.trans ((le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by positivity) hϱ) hD7) h3).trans (le_of_eq ?_))
    ring

end CoreLean.WilsonLoop

end
