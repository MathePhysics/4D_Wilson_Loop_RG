module

public import CoreLean.LAIIF24

@[expose] public section

/-! # `lem:derived-grid-maps`, the condition (iv) in the sequences of the two settings

BALABAN_CORE.tex, `lem:derived-grid-maps`, second statement, and `def:pair-space`(iv). The condition (iv) of the pair
spaces is stated with the derived configurations of the sequence `S` of the step, `derivedBoundsA_map` with those of the
walk sequence. The two are defined by two chosen charts and agree by the uniqueness of `lem:layer-pair`(iv);
`derived_cube_map_S` relates the derived configurations of `S` and `S'`, and the proof of `derivedBoundsA_map` with it
gives the transport of the condition (iv) from `S` to `S'`.
* `WGrid.derivedBoundsA_map_S`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

/-- **`derivedBoundsA_map` in the sequences of the two settings** (see the module documentation). -/
theorem derivedBoundsA_map_S [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ (c C r : ℝ), 0 < c ∧ 1 ≤ C ∧ 0 < r ∧
    ∀ (G : WGrid), hS G.T = h → ∀ (P : DerivedConstants hG G.T.L), P.Good →
      C * P.C_d * P.aV1' ≤ P.C_d' * min P.aV1 r → (G.T.L : ℝ) ^ 2 * (P.B₃ * (C * P.C_d * P.aV1')) ≤ c * P.C_d' →
    ∀ {mc j : ℕ} (hmc : mc ≤ G.T.mT) (hmc' : mc ≤ G.T'.mT) (hm₁ : P.m₁ ≤ mc) {a : ℕ} (_hmcM : mc + 1 ≤ a) (_ha : a ≤ G.T.mT) (_ha' : a ≤ G.T'.mT)
      (_hvdn : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (_hjn : j ≤ G.n + 1) (_hSz : ∀ m, 1 ≤ m → m ≤ j → GridSizesA G a mc m P.m₁)
      (_hMesh : G.S.L * P.R₂ * G.S.L ^ P.m₁ ≤ G.S.L ^ mc) (_hϱ : P.ϱ ≤ ((27 * G.S.L ^ mc : ℕ) : ℝ))
      (_hTor : 10 * G.S.L ^ mc < G.S.L ^ G.T.mT) (_hTor' : 10 * G.S.L ^ mc < G.S.L ^ G.T'.mT)
      {hX : ℕ} {CX : Set (Tor (ellT G.T.L G.T.mT))}
      (_hCX : CX ⊆ Lat (ellT G.T.L G.T.mT) (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T))
      (_hXX : G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX ⊆ G.X)
      {Xc' : Set (Tor (ellT G.T'.L G.T'.mT))}
      (_hXX' : G.T'.ef ⁻¹' Xc' =
        G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX))
      (α₀ : ℝ) (U V : Config N (SequenceAverages.N0 G.T)) (U' V' : Config N (SequenceAverages.N0 G.T'))
      (_hU : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX) μ →
        U' (G.τ.σ μ) (G.τ.map x) = U μ x)
      (_hV : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX) μ →
        V' (G.τ.σ μ) (G.τ.map x) = V μ x)
      (_hBl : ∀ m (hmk : m ≤ G.T.k) (Z : Set (Tor (ellT G.T.L G.T.mT))), 1 ≤ m → m ≤ j →
        Z ⊆ cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX →
        IsCubeUnion G.T (gridSide G.T (G.T.L ^ a) (m - 1)) Z →
        ∀ c, derivedDeviation G.S hG P mc m hmk hmc hm₁ Z
          (restrictSupport (derivedReblock G.S hG P mc m hmk hmc hm₁ Z)
            (SeqDom.ef (derivedReblock G.S hG P mc m hmk hmc hm₁ Z) ⁻¹' Z) U)
          (restrictSupport (derivedReblock G.S hG P mc m hmk hmc hm₁ Z)
            (SeqDom.ef (derivedReblock G.S hG P mc m hmk hmc hm₁ Z) ⁻¹' Z) V) c ∈ Gg.lieC),
      DerivedBoundsA G.S hG a P mc hmc hm₁ j (cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX)
          α₀ U V →
        DerivedBoundsA G.S' hG a (P.recast G.hL) mc hmc' hm₁ j Xc' α₀ U' V' := by
  obtain ⟨c, C, r, hc, hC1, hr0, hDCM⟩ := derived_cube_map_S Gg hG hGc hconn h hh
  refine ⟨c, C, r, hc, hC1, hr0, ?_⟩
  intro G hGh P hP hPC1 hPC2 mc j hmc hmc' hm₁ a hmcM ha ha' hvdn hjn hSz hMesh hϱ hTor hTor' hX CX hCX hXX Xc' hXX' α₀ U V U' V'
    hU hV hBl hDB m hm1 hmj hmk' Z' hZ'X hZ'c
  have hSzm := hSz m hm1 hmj
  have hmk : m ≤ G.T.k := (show m ≤ G.S'.k from hmk').trans G.hk.le
  have hmn : m ≤ G.n + 1 := hmj.trans hjn
  obtain ⟨hZ, hZe⟩ := G.S.L_odd.pow (n := a + (m - 1))
  have hZo : 2 * hZ + 1 = G.S.L ^ (a + (m - 1)) := hZe.symm
  have habM : a + (m - 1) ≤ a + G.n := by omega
  have hRZ : 2 * hZ < SequenceAverages.N0 G.T := by have := hSzm.hL5; omega
  have hRZ' : 2 * hZ < SequenceAverages.N0 G.T' := by have := hSzm.hL5'; omega
  obtain ⟨C', hC', rfl⟩ := hZ'c
  obtain ⟨C, hC, hZsub, hZX, hZZ⟩ := G.cubeUnion_pull (a := a) (b := m - 1) hZo hSzm.hab hSzm.hab' (vdA hvdn habM) hRZ hRZ'
    hCX hXX hXX' hC' hZ'X
  obtain ⟨hD1, hD2, hW⟩ := hDB m hm1 hmj hmk (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) hZsub ⟨C, hC, rfl⟩
  have hsubZ : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) μ →
      x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX) μ :=
    fun μ x hx => ⟨hZsub hx.1, hZsub hx.2⟩
  -- one derived configuration
  have key := fun (V₀ : Config N (SequenceAverages.N0 G.T)) (V₀' : Config N (SequenceAverages.N0 G.T'))
      (hV₀ : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX) μ →
        V₀' (G.τ.σ μ) (G.τ.map x) = V₀ μ x) =>
    hDCM G hGh P hP hPC1 hPC2 hmc hmc' hm₁ hmcM ha ha' hvdn hm1 hmn hmk hmk' hSzm hMesh hϱ hTor hTor' hC hC' hZX hZZ
      U V₀ U' V₀' (fun μ x hx => hU μ x (hsubZ μ x hx)) (fun μ x hx => hV₀ μ x (hsubZ μ x hx))
  obtain ⟨hD1', hE1⟩ := key V V' hV (hBl m hmk _ hm1 hmj hZsub ⟨C, hC, rfl⟩) hD1
  obtain ⟨hD2', hE2⟩ := key U U' hU (fun c => by
    rw [derivedDeviation_self]; exact GaugeGroup.lie_subset_lieC Gg.zero_mem_lie) hD2
  -- the bounds
  have hR : 2 * ((2 * hZ + 1) * 2 + hZ) < SequenceAverages.N0 G.T := by have := hSzm.hL5; omega
  have hR' : 2 * ((2 * hZ + 1) * 2 + hZ) < SequenceAverages.N0 G.T' := by have := hSzm.hL5'; omega
  have h5 : 5 * SequenceAverages.a0 G.T ≤ 2 * piSide (S := G.T) a (m - 1) := by
    rw [piSide_eq_a0]
    have h3 : 3 ≤ G.T.L ^ (a + (m - 1)) :=
      le_trans G.T.three_le_L (Nat.le_self_pow (by omega) _)
    have h3' : (3 : ℝ) ≤ ((G.T.L ^ (a + (m - 1)) : ℕ) : ℝ) := by exact_mod_cast h3
    have h0 := CoreLean.SequenceAverages.a0_pos G.T
    linarith only [mul_le_mul_of_nonneg_right h3' h0.le, h0]
  have ha : SequenceAverages.a0 G.S' = SequenceAverages.a0 G.S := by
    show eta G.S'.L G.S'.k = eta G.S.L G.S.k
    rw [G.hL, G.hk]
  have hsp : sp G.S'.L G.S'.k = sp G.S.L G.S.k := by rw [G.hL, G.hk]
  have haC : aC G.S' = aC G.S := by unfold aC; rw [ha]
  refine ⟨hD1', hD2', fun W' hW' => ?_⟩
  rw [ha, hsp, haC]
  have htr := fun (W : Config N (SequenceAverages.N0 G.T)) (hEW : ∀ μ y,
      y ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) μ → W' (G.τ.σ μ) (G.τ.map y) = W μ y)
      (hWW : W = derivedMinimiser G.S hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) U V ∨
        W = derivedMinimiser G.S hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) U U) =>
    G.bounds_transfer hG (a := a) (b := m - 1) hZo hSzm.hab hSzm.hab' (vdA hvdn habM) hC hC' hZX hZZ hR hR' W W' hEW h5
      hSzm.hN hSzm.hN' (aC G.T) _ _ _ (hW W hWW).1 (hW W hWW).2
  rcases hW' with rfl | rfl
  · exact htr _ hE1 (Or.inl rfl)
  · exact htr _ hE2 (Or.inr rfl)

end WGrid

end GridMaps
end CoreLean
