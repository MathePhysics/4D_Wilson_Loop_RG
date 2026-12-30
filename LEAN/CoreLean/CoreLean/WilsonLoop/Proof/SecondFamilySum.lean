module

public import CoreLean.WilsonLoop.Core.BasePointSum
public import CoreLean.WilsonLoop.Core.DensityMargin
public import CoreLean.WilsonLoop.Core.FinerPointSum
public import CoreLean.WilsonLoop.Proof.CellTermBound

/-!
# The second family of regular terms in the layers of a component

Core (`BALABAN_CORE.tex`), `prop:lower-scale-chain`, "The second family", and `prop:lumped-real`, "The terms attached to `Z`": at a real field `U` which is regular inside a set `Y`, the terms
`𝐄_c^{(j)}(X, U, z) - 𝐄_c^{(j)}(X, id, z)` with their base points in the layers of a set `Y₀` are together at most `∑_i N_i(Y₀) ∑_{j ≤ i} B ĝ_j^{-2} E^c_j`.  This is the part of `𝖤_n` with the
constants `E^c_j` (`CoreTerm.cellCost`).

A base point of the scale `j` in the layer `i ≥ j + 3` lies in a cube about which `U` is regular in the unit `a_{i-2}`, so that `exists_norm_sum_second_le` applies.  The unit `a_{i-2}` is taken
because the set in `π_n` of a domain has a margin of one layer of cubes of `π_{n-1}` only.  For `i ≤ j + 2` the terms are bounded by their suprema.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators _root_.CoreLean.RetainedGauge _root_.CoreLean.RetainedVariational PairConcrete RetainedSmallField RetainedUnit WalkFamilies _root_.CoreLean.Blocks Cubes CubeGrid Label

variable {N : ℕ} {G : GaugeGroup N}

/-- The constant of a finer term with a bound `K / g` of the weights, `g ≤ 1`, is at most `g^{-2}` times the constant with `K`. -/
theorem finerConst_div_le {K g lam T c : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : finerConst (K / g) lam T c ≤ (g ^ 2)⁻¹ * finerConst K lam T c := by
  have h1 : 1 ≤ (g ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hg.le hg1)
  have h2 : 0 ≤ (4096 * lam * T) ^ 4 + (lam / c) ^ 4 := by positivity
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  have h4 : (8 * (K / g) * lam * T) ^ 2 = (g ^ 2)⁻¹ * (8 * K * lam * T) ^ 2 := by
    field_simp
  unfold finerConst
  rw [h4]
  linarith only [h3]

/-- A bound of the regularity of a field which is small against a block size `M` and two constants. -/
theorem exists_regularity_le {M c Bt : ℝ} (hM : 0 < M) (hc : 0 < c) (hBt : 0 ≤ Bt) : ∃ ᾱ : ℝ, 0 < ᾱ ∧ M * ᾱ ≤ c ∧ Bt * (M * ᾱ) ≤ 1 / 64 ∧ ᾱ ≤ 1 / 64 := by
  have hB1 : 0 < Bt * M + 1 := by positivity
  refine ⟨min (c / M) (min (1 / 64 / (Bt * M + 1)) (1 / 64)), lt_min (by positivity) (lt_min (by positivity) (by norm_num)),
    (le_div_iff₀' hM).1 (min_le_left _ _), ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
  have h1 := (le_div_iff₀' hB1).1 ((min_le_right (c / M) (min (1 / 64 / (Bt * M + 1)) (1 / 64))).trans (min_le_left _ _))
  have h2 : 0 ≤ min (c / M) (min (1 / 64 / (Bt * M + 1)) (1 / 64)) := le_min (by positivity) (le_min (by positivity) (by norm_num))
  rw [← mul_assoc]
  linarith only [h1, h2]

/-- **A field which is regular inside `Y` is regular about a cube of the layer `p + 2` in the unit `a_p`**, if the cube is at a distance of at least `Ma_{n-1}` from the complement of `Y`. -/
theorem Label.IsRegularInside.regular_siteBox_centre {C : CubeSystem} {n j : ℕ} {ℓ : Label C n} {hj : j ≤ C.k} {hG : G.LieInput} {Y : Finset (Site C.size)} {α : ℝ} {U : GField G C.size}
    (hU : ℓ.IsRegularInside hG Y α U) (hL : 49 ≤ C.L) {b : (C.pi j hj).Idx} {p : ℕ} (hp1 : 1 ≤ p) (hp : ℓ.cellLayer hj b = p + 2)
    (hY : ∀ y ∉ Y, C.M * C.L ^ (n - 1) ≤ dinf ((C.pi j hj).centre b) y) :
    (∀ q ∈ plaquettesIn (siteBox ((C.pi j hj).centre b) (14 * (C.M * C.L ^ p))), (plaqDev U q : ℝ) ≤ α * (C.spacing 0 / C.spacing p) ^ 2) ∧
      ∀ b' ∈ innerBondsIn (siteBox ((C.pi j hj).centre b) (14 * (C.M * C.L ^ p))), ‖current (C.spacing 0 : ℂ) hG U.toConfig b'.1 b'.2‖ ≤ α / C.spacing p ^ 3 := by
  have hin : p + 2 ≤ n := hp ▸ ℓ.topLayer_le _
  refine hU p hp1 (by omega) _ (fun x hx => ?_) fun x hx y hy => ?_
  · have h2 : (C.pi j hj).centre b ∈ ℓ.Ω (p + 2) := hp ▸ Label.centre_mem_Ω_cellLayer
    refine ℓ.mem_Ω_of_dinf_le (by omega) (ℓ.toDomainSeq.Ω_succ_subset _ h2) ((mem_siteBox.1 hx).trans ?_)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  · have h2 := hY y hy
    have h3 := mem_siteBox.1 hx
    have h4 := dinf_triangle ((C.pi j hj).centre b) x y
    rw [dinf_comm] at h3
    have h5 : 49 * (C.M * C.L ^ p) ≤ C.M * C.L ^ (n - 1) :=
      calc 49 * (C.M * C.L ^ p) ≤ C.L * (C.M * C.L ^ p) := Nat.mul_le_mul_right _ hL
        _ = C.M * C.L ^ (p + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (by omega))
    omega

/-- **The second family of regular terms in the layers of a set** (Core `prop:lower-scale-chain`, "The second family"; `prop:lumped-real`): beyond a block size there are `ᾱ > 0` and a number `B`
such that at a field `U` which is regular inside `Y` with the constant `ᾱ`, the terms of the scales `j ≤ n` with their base points in the layers of `Y₀`, at a distance of at least `Ma_{n-1}`
from the complement of `Y`, are together at most `∑_i N_i(Y₀) ∑_{j ≤ i} B ĝ_j^{-2} e_j`. -/
theorem exists_norm_sum_secondFamily_le [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) :
    ∃ m₀ : ℕ, ∀ eM : ℕ, m₀ ≤ eM → ∀ K : ℝ, 0 ≤ K → ∃ ᾱ B : ℝ, 0 < ᾱ ∧ 0 ≤ B ∧
      ∀ C : CubeSystem, C.L = L → C.eM = eM → ∀ {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R) {n : ℕ} (t : CoreTerm C G n)
        {E : ∀ j : Fin n, RegularFamily N (C.pi (j + 1) (t.label.succ_le_k j)) (C.cells (j + 1) (t.label.succ_le_k j))}
        {𝔒 : Fin n → ∀ X : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)), Set (RetainedSmallField.PairOn (N := N) D.toSeqDom X × SupportedConfig D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom X) N)}
        {e : Fin n → ℝ} {κ β : ℝ} {ĝ : ℕ → ℝ} {w₀ : Fin n → QWeights}, (∀ j : Fin n, 0 ≤ e j) → kappaC + 1 ≤ κ → 0 ≤ β → β ≤ 1 → (∀ l ≤ n, 0 < ĝ l ∧ ĝ l ≤ 1) → (∀ j : Fin n, (j : ℕ) + 4 ≤ n → (w₀ j).Le N (K / ĝ (j + 1))) →
        (∀ j : Fin n, (E j).IsRegularAlong G (torusOver D (t.label.succ_le_k j) (𝔒 j)) (e j) κ) →
        (∀ j : Fin n, ∀ X ∈ Cubes.domains (C.pi (j + 1) (t.label.succ_le_k j)).num, (PairOn.trivial : PairOn N _) ∈ overPairs (torusOver D (t.label.succ_le_k j) (𝔒 j)) X) →
        (∀ j : Fin n, (j : ℕ) + 4 ≤ n → ∀ X ∈ Cubes.domains (C.pi (j + 1) (t.label.succ_le_k j)).num, ∀ P : QCoord hG D.toSeqDom,
          semZ hG D.toSeqDom (C.toTorus ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites X)) (j + 1) β (w₀ j) P < 1 →
          (restrictPair D.toSeqDom (C.toTorus ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites X)) (P.toQuint.cfg (aC D.toSeqDom)) (P.toQuint.second (aC D.toSeqDom) hG),
            restrictSupport D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom (C.toTorus ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites X))) 1) ∈
              𝔒 j (C.toTorus ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites X))) →
        (∀ (j : Fin n) (Y), ∀ p ∈ 𝔒 j Y, ∀ v : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, v x ∈ G.carrier) → (gaugePair D.toSeqDom v p.1, supportGauge p.2 v) ∈ 𝔒 j Y) →
      ∀ {Y Y₀ : Finset (Site C.size)} {U : GField G C.size}, t.label.IsRegularInside hG Y ᾱ U →
      ∀ {𝒬 : ∀ j : Fin n, Finset (C.cells (j + 1) (t.label.succ_le_k j)).Idx} {s : ∀ j : Fin n, (C.cells (j + 1) (t.label.succ_le_k j)).Idx → Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx)},
        (∀ j : Fin n, ∀ z ∈ 𝒬 j, (j : ℕ) + 1 ≤ t.label.cellLayer (t.label.succ_le_k j) ((C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z)) ∧
          (C.pi (j + 1) (t.label.succ_le_k j)).sites ((C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z)) ⊆ Y₀) →
        (∀ j : Fin n, (j : ℕ) + 3 ≤ n → ∀ z ∈ 𝒬 j, ∀ y ∉ Y, C.M * C.L ^ (n - 1) ≤
          dinf ((C.pi (j + 1) (t.label.succ_le_k j)).centre ((C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z))) y) →
        (∀ j : Fin n, ∀ z ∈ 𝒬 j, ∀ X ∈ s j z, X ∈ Cubes.domains (C.pi (j + 1) (t.label.succ_le_k j)).num ∧ z ∈ (C.cells (j + 1) (t.label.succ_le_k j)).pointsIn ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites X) ∧
          PairOn.ofCurrent (C.spacing 0 : ℂ) hG _ U.toConfig ∈ overPairs (torusOver D (t.label.succ_le_k j) (𝔒 j)) X) →
        ‖∑ j : Fin n, ∑ z ∈ 𝒬 j, ∑ X ∈ s j z, (E j X (PairOn.ofCurrent (C.spacing 0 : ℂ) hG _ U.toConfig) z - E j X .trivial z)‖ ≤
          ∑ i : Fin n, (∑ j : Fin n with j ≤ i, B * ((ĝ (j + 1) ^ 2)⁻¹ * e j)) * (t.layerCount (i + 1) (t.label.succ_le_k i) Y₀ : ℝ) := by
  classical
  have hcx : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
  obtain ⟨m₀, c, Bt, hc, hBt, H⟩ := exists_norm_sum_second_le (N := N) hG hcx hsimple hL
  refine ⟨m₀, fun eM hm K hK => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hM0 : 0 < (L : ℝ) ^ eM := pow_pos hL0 _
  have hD7 : 0 ≤ 24 * Real.exp 1 * PolymerGrid.D7 := by rw [PolymerGrid.D7_eq]; positivity
  obtain ⟨F, hF⟩ : ∃ F, F = finerConst K (2 ^ 22 * (L : ℝ) ^ eM) (1 / 64) ((L : ℝ) ^ eM / 2) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ finerConst_nonneg
  -- the bound of the regularity of the field
  obtain ⟨ᾱ, hᾱ, hᾱc, hᾱT, hᾱ1⟩ := exists_regularity_le hM0 hc hBt
  refine ⟨ᾱ, (L : ℝ) ^ 8 * (2 + F) * (24 * Real.exp 1 * PolymerGrid.D7), hᾱ, by positivity, ?_⟩
  intro C hCL hCe R _ D n t E 𝔒 e κ β ĝ w₀ he hκ hβ0 hβ1 hĝ hw₀ hE htriv hcl hgauge Y Y₀ U hU 𝒬 s h𝒬 hY hs
  subst hCL
  have hCM : ((C.M : ℕ) : ℝ) = (C.L : ℝ) ^ eM := by
    rw [CubeSystem.M, hCe]
    exact Nat.cast_pow _ _
  have ha : ∀ j : Fin n, 0 ≤ (C.L : ℝ) ^ 8 * (2 + F) * (24 * Real.exp 1 * PolymerGrid.D7) * ((ĝ (j + 1) ^ 2)⁻¹ * e j) := fun j =>
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (he j))
  refine le_trans ?_ (t.sum_basePoints_le ha h𝒬)
  refine norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun z hz => ?_
  -- one base point
  obtain ⟨b, hb⟩ : ∃ b, b = (C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z) := ⟨_, rfl⟩
  have h1 := (h𝒬 j z hz).1
  have hYz := fun h => hY j h z hz
  rw [← hb] at h1 hYz ⊢
  obtain ⟨i, hi⟩ : ∃ i, i = t.label.cellLayer (t.label.succ_le_k j) b := ⟨_, rfl⟩
  have hin : i ≤ n := hi ▸ t.label.topLayer_le _
  have hg1 : 1 ≤ (ĝ (j + 1) ^ 2)⁻¹ := (one_le_inv₀ (pow_pos (hĝ (j + 1) j.2).1 2)).2 (pow_le_one₀ (hĝ (j + 1) j.2).1.le (hĝ (j + 1) j.2).2)
  rw [← hi] at h1 ⊢
  by_cases hfar : (j : ℕ) + 4 ≤ i
  · -- the field is regular near the cube in the unit of the layer `i - 2`
    obtain ⟨p, hp⟩ : ∃ p, i = p + 2 := ⟨i - 2, by omega⟩
    have hjp : (j : ℕ) + 1 < p := by omega
    have hpk : p + 1 ≤ C.k := (by omega : p + 1 ≤ n).trans t.label.ord_le
    obtain ⟨hpl, hcu⟩ := hU.regular_siteBox_centre hL (by omega) (hi ▸ hp) (hYz (by omega))
    have h2 := H C rfl (Nat.pow_le_pow_right C.L_pos (hCe ▸ hm)) D hpk (by omega) (Nat.succ_pos j) hjp (he j) hκ (hE j) hβ0 hβ1 (div_nonneg hK (hĝ (j + 1) j.2).1.le) (hw₀ j (by omega)) (hcl j (by omega)) (hgauge j)
      hᾱ.le (hCM ▸ hᾱc) (U := U) (z := z) (hb ▸ hpl) (hb ▸ hcu) (T := 1 / 64) (by norm_num) (hCM ▸ hᾱT) hᾱ1 le_rfl (s := s j z) (hs j z hz)
    have hlam : finerLam D.toSeqDom = 2 ^ 22 * (C.L : ℝ) ^ eM := by rw [← hCe]; rfl
    have h3 := finerConst_div_le (K := K) (lam := 2 ^ 22 * (C.L : ℝ) ^ eM) (T := 1 / 64) (c := (C.L : ℝ) ^ eM / 2) (hĝ (j + 1) j.2).1 (hĝ (j + 1) j.2).2
    rw [← hF] at h3
    rw [hlam, hCM] at h2
    refine h2.trans ?_
    have h4 : (C.L : ℝ) ^ (i - ((j : ℕ) + 1)) = (C.L : ℝ) ^ (p - ((j : ℕ) + 1)) * (C.L : ℝ) ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [h4]
    have h5 : 0 < ((C.L : ℝ) ^ (p - ((j : ℕ) + 1))) ^ 4 := by positivity
    calc _ ≤ e j * (((ĝ (j + 1) ^ 2)⁻¹ * (2 + F)) / ((C.L : ℝ) ^ (p - ((j : ℕ) + 1))) ^ 4) * (24 * Real.exp 1 * PolymerGrid.D7) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_left (by linarith only) (by positivity))) h5.le) (he j)) hD7
      _ = _ := by
          field_simp
  · -- the bound by the suprema
    have h2 := (hE j).norm_sum_sub_trivial_le hκ (he j) (z := z) (s := s j z) (q := fun X => PairOn.ofCurrent (C.spacing 0 : ℂ) hG _ U.toConfig) fun X hX => by
      obtain ⟨a1, a2, a3⟩ := hs j z hz X hX
      exact ⟨a1, a2, a3, htriv j X a1⟩
    refine h2.trans ?_
    have h3 : 1 ≤ (C.L : ℝ) ^ 8 * (((C.L : ℝ) ^ (i - ((j : ℕ) + 1)))⁻¹) ^ 4 := by
      rw [← inv_pow, ← pow_mul, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_right₀ hL1 (by omega)
    have h4 : 2 * e j * (24 * Real.exp 1 * PolymerGrid.D7) ≤ (2 + F) * (ĝ (j + 1) ^ 2)⁻¹ * e j * (24 * Real.exp 1 * PolymerGrid.D7) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (he j)) hD7
      have h5 := mul_le_mul (by linarith only [hF0] : (2 : ℝ) ≤ 2 + F) hg1 zero_le_one (by linarith only [hF0])
      linarith only [h5]
    refine h4.trans ((le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by positivity) (he j)) hD7) h3).trans (le_of_eq ?_))
    ring

end CoreLean.WilsonLoop

end
