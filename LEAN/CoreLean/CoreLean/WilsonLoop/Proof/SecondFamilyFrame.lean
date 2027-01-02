module

public import CoreLean.RetainedLandauBox
public import CoreLean.WilsonLoop.Core.RTermsLink
public import CoreLean.WilsonLoop.Core.StepClass
public import CoreLean.WilsonLoop.Proof.SecondFamilySum

/-!
# The second family of regular terms of a density in the layers of a component

Core (`BALABAN_CORE.tex`), `prop:lower-scale-chain`, "The second family", for the terms `𝐄_c^{(j)}` of a density of the construction: the pairs of the class `𝔓_j(X)` contain the pairs near the
trivial pair (`exists_quint_mem_derivedOver`), and the weights of the scale `j` are at most a multiple of `ĝ_j^{-1}`, since the radii `ρ_{0,j}` are at least a multiple of `ĝ_j`.

* `StepFrame.exists_norm_sum_secondFamily_le`: the bound by `∑_i N_i ∑_{j ≤ i} B ĝ_j^{-2} E^c_j`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators _root_.CoreLean.RetainedGauge _root_.CoreLean.RetainedVariational PairConcrete RetainedSmallField RetainedUnit WalkFamilies
  _root_.CoreLean.Blocks Cubes CubeGrid Label

variable {N : ℕ} {G : GaugeGroup N}

/-- **The second family of regular terms of a density in the layers of a set** (Core `prop:lower-scale-chain`, "The second family"; `prop:lumped-real`): beyond a block size there are `ᾱ > 0`,
`τ > 0`, and a number `B` such that for a frame of the construction with the radii `ρ_{1,j} ≤ τ` and `ρ_{0,j} ≥ c_r ĝ_j`, whose reference sequence is the torus up to the scale `n`, and a field `U`
which is regular inside `Y` with the constant `ᾱ`, the terms of the second family at the scales `j ≤ n` with their base points in the layers of `Y₀`, at a distance of at least `Ma_{n-1}` from the
complement of `Y`, are together at most `∑_i N_i(Y₀) ∑_{j ≤ i} B ĝ_j^{-2} E^c_j`.
The least block size comes before the numbers `P₀` of the spaces of pairs; `ᾱ`, `τ` and `B` come
after them. -/
theorem StepFrame.exists_norm_sum_secondFamily_le [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) (R₀ : SeqDom) (hL : 49 ≤ R₀.L) :
    ∃ m₀ : ℕ, ∀ {P₀ : DerivedConstants hG R₀.L}, P₀.Good → ∀ eM : ℕ, m₀ ≤ eM → ∀ CJ cρ cr : ℝ, 0 < CJ → 0 < cρ → cρ ≤ 1 → 0 < cr → ∃ ᾱ τ B : ℝ, 0 < ᾱ ∧ 0 < τ ∧ 0 ≤ B ∧
      ∀ C : CubeSystem, C.L = R₀.L → C.eM = eM → ∀ Φ : StepFrame C G, Φ.HasClass → Φ.Q₀.P.SameNumbers P₀ → Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb → 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM → 27 ≤ Φ.R₁ →
        kappaC + 1 ≤ Φ.c.κ → Φ.ρ.CJ = CJ → Φ.ρ.c = cρ → (∀ i, 0 < Φ.ρ.ρ₀ i) → Monotone Φ.ρ.ρ₀ → ∀ {n : ℕ} (t : CoreTerm C G n), (∀ i ≤ n, Φ.D₀.toSeqDom.Ω i = Set.univ) →
        (∀ i ≤ n, 0 < Φ.ρ.ρ₁ i ∧ Φ.ρ.ρ₁ i ≤ τ ∧ Φ.ρ.ρ₁ i ≤ τ * Φ.c.ᾱ₀ ∧ Φ.ρ.ρ₁ i ≤ Φ.c.ᾱ₁ ∧ Φ.ρ.ρ₀ i ≤ CJ * Φ.c.ᾱ₀ ∧ cr * Φ.s.ĝ i ≤ Φ.ρ.ρ₀ i ∧ 0 < Φ.s.ĝ i ∧ Φ.s.ĝ i ≤ 1 ∧ 0 ≤ Φ.c.Ec i) →
        ∀ (D : DensityCouplings N C), (∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (D.Ec j hj).IsRegularAlong G (Φ.Sp.derivedOver j hj) (Φ.c.Ec j) Φ.c.κ) →
      ∀ {Y Y₀ : Finset (Site C.size)} {U : GField G C.size}, t.label.IsRegularInside Φ.c.hG Y ᾱ U →
      ∀ {𝒬 : ∀ j : Fin n, Finset (C.cells (j + 1) (t.label.succ_le_k j)).Idx} {s : ∀ j : Fin n, (C.cells (j + 1) (t.label.succ_le_k j)).Idx → Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx)},
        (∀ j : Fin n, ∀ z ∈ 𝒬 j, (j : ℕ) + 1 ≤ t.label.cellLayer (t.label.succ_le_k j) ((C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z)) ∧
          (C.pi (j + 1) (t.label.succ_le_k j)).sites ((C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z)) ⊆ Y₀) →
        (∀ j : Fin n, (j : ℕ) + 3 ≤ n → ∀ z ∈ 𝒬 j, ∀ y ∉ Y, C.M * C.L ^ (n - 1) ≤
          dinf ((C.pi (j + 1) (t.label.succ_le_k j)).centre ((C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z))) y) →
        (∀ j : Fin n, ∀ z ∈ 𝒬 j, ∀ X ∈ s j z, X ∈ Cubes.domains (C.pi (j + 1) (t.label.succ_le_k j)).num ∧ z ∈ (C.cells (j + 1) (t.label.succ_le_k j)).pointsIn ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites X) ∧
          PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ U.toConfig ∈ Φ.Sp.derived (j + 1) (t.label.succ_le_k j) X) →
        ‖∑ j : Fin n, ∑ z ∈ 𝒬 j, ∑ X ∈ s j z, (D.Ec (j + 1) (t.label.succ_le_k j) X (PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ U.toConfig) z - D.Ec (j + 1) (t.label.succ_le_k j) X .trivial z)‖ ≤
          ∑ i : Fin n, (∑ j : Fin n with j ≤ i, B * ((Φ.s.ĝ (j + 1) ^ 2)⁻¹ * Φ.c.Ec (j + 1))) * (t.layerCount (i + 1) (t.label.succ_le_k i) Y₀ : ℝ) := by
  have h28 : 28 ≤ R₀.L := by omega
  have hLR : (1 : ℝ) ≤ R₀.L := by exact_mod_cast (by omega : 1 ≤ R₀.L)
  obtain ⟨m₁, hBox⟩ := retained_landau_box R₀ G hG G.isClosed_mats G.isConnected_carrier
  have hSize : 2 ≤ 21 * R₀.L * R₀.L ^ m₁ := by
    have h1 : 1 ≤ R₀.L ^ m₁ := Nat.one_le_pow _ _ (by omega)
    nlinarith only [h1, hL]
  obtain ⟨m₂, Hsum⟩ := _root_.CoreLean.WilsonLoop.exists_norm_sum_secondFamily_le (N := N) hG hsimple hL
  refine ⟨max m₂ (m₁ + 3), fun {P₀} hP₀ eM hm CJ cρ cr hCJ hcρ hcρ1 hcr => ?_⟩
  -- only the numbers of the pairs near the trivial pair read `P₀`, and they enter `τ`
  obtain ⟨cdl, Crm, hcdl, hCrm, Hmem⟩ := exists_quint_mem_derivedOver (N := N) (hG := hG) G.isClosed_mats G.isConnected_carrier h28 hP₀ hSize hBox
  obtain ⟨hm2, hm1⟩ := max_le_iff.1 hm
  have hM0 : 0 < (R₀.L : ℝ) ^ eM := pow_pos (zero_lt_one.trans_le hLR) _
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ 31 * Real.sqrt N * (R₀.L : ℝ) ^ 3 * CJ / (cρ * cr) := ⟨_, rfl⟩
  obtain ⟨ᾱ, B, hᾱ, hB, Hsum⟩ := Hsum eM hm2 K (by rw [hK]; positivity)
  refine ⟨ᾱ, min (cdl / (2 * (R₀.L : ℝ) ^ eM)) (min (1 / 512) (1 / (2 * Crm))), B, hᾱ, lt_min (by positivity) (lt_min (by norm_num) (by positivity)), hB, ?_⟩
  intro C hCL hCe Φ hcl hSame hϱ hMc h27 hκ hΦJ hΦc h0 hmono n t hΩ hnum D hreg Y Y₀ U hU 𝒬 s h𝒬 hY hs
  have hcx := hcl.complex
  -- the class of a scale
  have hover : ∀ j : Fin n, Φ.Sp.derivedOver (j + 1) (t.label.succ_le_k j) = torusOver Φ.D₀ (t.label.succ_le_k j)
      (orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots (j + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁) := fun j => hcl.derivedOver_eq _ _
  refine Hsum C hCL hCe Φ.D₀ t (E := fun j => D.Ec (j + 1) (t.label.succ_le_k j)) (𝔒 := fun j => orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots (j + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁)
    (e := fun j => Φ.c.Ec (j + 1)) (κ := Φ.c.κ) (β := Φ.Q₀.βd) (ĝ := Φ.s.ĝ) (w₀ := fun j => Φ.ρ.trivWeights Φ.D₀.toSeqDom.L (j + 1)) (fun j => (hnum (j + 1) j.2).2.2.2.2.2.2.2.2) hκ
    Φ.Q₀.βd_pos.le Φ.Q₀.βd_lt_one.le (fun l hl => ⟨(hnum l hl).2.2.2.2.2.2.1, (hnum l hl).2.2.2.2.2.2.2.1⟩) (fun j hj => ?_) (fun j => ?_) (fun j X _ => ?_) (fun j hj X _ P hP => ?_)
    (fun j X p hp v hv => gauge_mem_orbitOver hp hv) hU h𝒬 hY fun j z hz X hX => ?_
  · -- the weights
    obtain ⟨-, -, -, -, -, h1, h2, -⟩ := hnum (j + 1) j.2
    refine StepRadii.trivWeights_le hcl.valid (hΦc ▸ hcρ) (hΦc ▸ hcρ1) (mul_pos hcr h2) h1 (h1.trans (hmono (Nat.le_succ _))) (le_of_eq ?_)
    rw [hK, hΦJ, hΦc, ← hCL]
    show 2 ^ 31 * Real.sqrt N * (C.L : ℝ) ^ 3 * CJ / (cρ * (cr * Φ.s.ĝ (j + 1))) = _
    field_simp
  · rw [← hover]
    exact hreg _ _ (Nat.succ_pos _) j.2
  · have h1 := hcl.trivial_over (j + 1) (t.label.succ_le_k j) (C.toTorus ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites X))
    have h2 : (Φ.D₀.pairAt ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites X) ((1 : Config N _), current (aC Φ.D₀.toSeqDom) Φ.c.hG 1), (1 : Config N C.size)) ∈ torusOver Φ.D₀ (t.label.succ_le_k j)
        (orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots (j + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁) X := DomainSeq.pairAt_mem_torusOver_iff.2 h1
    rw [current_one] at h2
    exact ⟨1, h2⟩
  · -- the pairs near the trivial pair
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := hnum (j + 1) j.2
    have hn := t.label.ord_le
    have hd := hcl.numbers (j + 1) (t.label.succ_le_k j)
    obtain ⟨b1, b2⟩ := le_min_iff.1 a2
    obtain ⟨b2, b3⟩ := le_min_iff.1 b2
    have hᾱ₀ : 0 ≤ Φ.c.ᾱ₀ := nonneg_of_mul_nonneg_right ((h0 (j + 1)).le.trans a5) hCJ
    have hρ1 : ∀ i ≤ (j : ℕ) + 1, 0 ≤ Φ.ρ.ρ₁ i := fun i hi => (hnum i (hi.trans j.2)).1.le
    refine derivedOver_subset_orbitOver (Hmem Φ.D₀.toSeqDom Φ.Q₀ hCL hSame hϱ h27 ((Nat.pow_le_pow_iff_right (show 1 < C.L by omega)).1 ((Nat.le_mul_of_pos_left _ (by omega)).trans hMc)) hMc
      (show m₁ ≤ C.eM by omega) ?_ (show 1 ≤ C.eM by omega) hcl.valid h0 (hΦc ▸ hcρ) (show (j : ℕ) + 1 + 1 ≤ C.k by omega) hd.torus a1
      (fun i hi => ?_) (fun i hi => ?_) ?_ b2 ?_ a4 ?_ (trivialRoot_mem_stepRoots _ Φ.c.hG le_rfl) (show (j : ℕ) + 1 + 1 ≤ C.k by omega) ?_ hP)
    · show C.L * (21 * R₀.L * C.L ^ m₁) ≤ C.L ^ C.eM
      rw [← hCL]
      calc C.L * (21 * C.L * C.L ^ m₁) ≤ C.L * (C.L * C.L * C.L ^ m₁) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
        _ = C.L ^ (m₁ + 3) := by ring
        _ ≤ _ := Nat.pow_le_pow_right C.L_pos (by omega)
    · have h1 := hcl.third₀ i (hi.trans (t.label.succ_le_k j))
      linarith only [h1, h0 i]
    · have h1 := hcl.third₁ i (hi.trans (t.label.succ_le_k j))
      linarith only [h1, hρ1 i hi]
    · show (C.L : ℝ) ^ C.eM * (2 * Φ.ρ.ρ₁ (j + 1)) ≤ cdl
      rw [hCe, hCL]
      have h1 := (le_div_iff₀' (by positivity)).1 b1
      linarith only [h1]
    · have h1 := (a3.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hᾱ₀))
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀' (by positivity)] at h1
      linarith only [h1]
    · rw [hΦJ]
      exact (div_le_iff₀' hCJ).2 a5
    · rw [hΩ (j + 1) j.2]
      exact Set.subset_univ _
  · obtain ⟨a1, a2, a3⟩ := hs j z hz X hX
    refine ⟨a1, a2, ?_⟩
    rw [← hover]
    exact a3

end CoreLean.WilsonLoop

end
