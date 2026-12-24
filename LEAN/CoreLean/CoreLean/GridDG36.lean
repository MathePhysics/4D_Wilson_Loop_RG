module

public import CoreLean.GridDG31
public import CoreLean.GridDG3

@[expose] public section

/-! # `lem:derived-grid-maps`, DG13b: the minimal sequences of corresponding unions of cubes of `π_{m-1}`

For corresponding unions `Z`, `Z'` of cubes of `π_{m-1}` (side `L^{m_M + m - 1}a₀`) with `M_c L ≤ M`, `m ≤ n + 1`:

* the domains of the minimal sequences of order `m` correspond under `τ`, and those of `Z` lie in `X`
  (`minimalDomain_map`, the divisibility of the vector of `τ` by `L^{M_c + m}` from that by `L^{m_M + n + 1}`);
* both supports have the wide collar (`minimal_support_collar`, `Z` being a union of cubes of `π^{M_c}` at the level
  `m_M - m_c + m - 1`, `gridSide_eq_mc`).
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex WalkLocal RetainedVariational

/-- The side `L^{a+j}a₀` as a side of the grid of the cells of side `L^{m_c}a₀`, for `m_c ≤ a`. -/
lemma piSide_eq_mc (T : SeqDom) {mc a j : ℕ} (hmc : mc ≤ a) :
    piSide (S := T) a j = gridSide T (T.L ^ mc) (a - mc + j) := by
  unfold piSide gridSide sp
  push_cast
  have e : a = mc + (a - mc) := by omega
  conv_lhs => rw [e]
  rw [pow_add, pow_add]
  ring

namespace WGrid

variable (G : WGrid)

/-- **The minimal sequences of corresponding unions of cubes of `π_{m-1}`** (see the module documentation). -/
theorem minimal_geometry {m₁ mc m R₂ hZ a : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
    (hmc' : mc ≤ G.T'.mT) (hm1 : 1 ≤ m) (hmn : m ≤ G.n + 1) (hmcM : mc + 1 ≤ a)
    (hZo : 2 * hZ + 1 = G.S.L ^ (a + (m - 1)))
    (hm0 : mc + m ≤ G.T.mT + G.T.k) (hm0' : mc + m ≤ G.T'.mT + G.T'.k)
    (hsz : 2 * (G.S.L ^ (mc + m) + 27 * G.S.L ^ (mc + m) + G.S.L ^ m₁ + 1) < SequenceAverages.N0 G.T)
    (hsz' : 2 * (G.S.L ^ (mc + m) + 27 * G.S.L ^ (mc + m) + G.S.L ^ m₁ + 1) < SequenceAverages.N0 G.T')
    (hMesh : G.S.L * R₂ * G.S.L ^ m₁ ≤ G.S.L ^ mc) (ha_le : a ≤ G.T.mT) (ha_le' : a ≤ G.T'.mT)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (mc + m) : ℕ) : ℤ) ∣ G.τ.v μ)
    {C : Set (Tor (ellT G.T.L G.T.mT))} (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a (m - 1)))
    {C' : Set (Tor (ellT G.T'.L G.T'.mT))} (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') a (m - 1)))
    (hZX : G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C ⊆ G.X)
    (hZZ : G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') a (m - 1)) C' =
      G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) :
    (∀ i, 1 ≤ i → i ≤ m →
      G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') i =
        G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) i)) ∧
    (∀ i, 1 ≤ i → i ≤ m →
      G.T.ef ⁻¹' minimalDomain G.T m₁ mc (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) i ⊆ G.X) ∧
    RetainedSupportWideCollar (minimalSeq G.T m₁ mc (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) m hm hmc)
      m₁ R₂ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) ∧
    RetainedSupportWideCollar (minimalSeq G.T' m₁ mc (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') m hm' hmc')
      m₁ R₂ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') := by
  have hs : piSide (S := G.T) a (m - 1) = ((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    rw [piSide_eq_a0, hZo]; rfl
  have hs' : piSide (S := G.T') a (m - 1) = ((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T' := by
    rw [piSide_eq_a0, hZo, show G.T'.L = G.S.L from G.hL]
  -- the domains
  have hv := hvd
  have hC0 : C ⊆ Lat (ellT G.T.L G.T.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) := hs ▸ hC
  have hC0' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') := hs' ▸ hC'
  have hZX0 : G.T.ef ⁻¹' cubesOf G.T (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C ⊆ G.X := hs ▸ hZX
  have hZZ0 : G.T'.ef ⁻¹' cubesOf G.T' (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C' =
      G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C) := by
    rw [← hs, ← hs']; exact hZZ
  have hdom := G.minimalDomain_map (m₁ := m₁) (mc := mc) (m₀ := m) hv hm0 hm0' hsz hsz' hC0 hC0' hZX0 hZZ0
  refine ⟨fun i hi1 him => ?_, fun i hi1 him => ?_, ?_, ?_⟩
  · rw [hs, hs']; exact (hdom i hi1 him).1
  · rw [hs]; exact (hdom i hi1 him).2
  · -- the wide collar in the first setting
    have hmcM0 : mc ≤ a := by omega
    have hX : IsCubeUnion G.T (gridSide G.T (G.T.L ^ mc) (a - mc + (m - 1)))
        (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) := by
      rw [← piSide_eq_mc G.T hmcM0]; exact ⟨C, hC, rfl⟩
    exact minimal_support_collar G.T (by omega) (by omega) hm hmc hX hMesh
  · -- the wide collar in the second setting
    have hmcM0 : mc ≤ a := by omega
    have hX : IsCubeUnion G.T' (gridSide G.T' (G.T'.L ^ mc) (a - mc + (m - 1)))
        (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') := by
      rw [← piSide_eq_mc G.T' hmcM0]; exact ⟨C', hC', rfl⟩
    have hMesh' : G.T'.L * R₂ * G.T'.L ^ m₁ ≤ G.T'.L ^ mc := by
      rw [show G.T'.L = G.S.L from G.hL]; exact hMesh
    exact minimal_support_collar G.T' (by omega) (by omega) hm' hmc' hX hMesh'

end WGrid

end GridMaps
end CoreLean
