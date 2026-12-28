module

public import CoreLean.LAPairPush
public import CoreLean.LAIIF21

@[expose] public section

/-! # The determining points of corresponding minimal sequences, and the derived minimiser at transported data

BALABAN_CORE.tex, `lem:layer-pair`(iv) at the transported critical data: "its derived minimiser `U_{l,□₀}(𝐔^Y; U₀)` is
the transform of `𝐔^Y` by a gauge transformation which is `id` at the points of the determining set of the minimal
sequence of `□₀`". The determining set `𝐁 = ⨆_j Γ_j` (`BPt`) of the minimal sequence (not reblocked) of `Z` and of its
image correspond: a site of `X̂` lies in `Γ_i` iff its image does (`Γ_map_iff_M`: `Γ_i = (Ω_i ∩ T^{(i)}) \ Ω_{i+1}`, the
domains by `minSeq_Ω_iff`, the lattices by `inLat_ofs_iff`; as `Γ_map_iff` for the reblocked sequence). So if
`U_{l,□₀}(𝐔^Y; U₀) = (𝐔^Y)^g` on the bonds of `□₀` with `g = id` at the determining points, and the derived minimiser of the
second setting at the transported data is carried (`derived_cube_map`), then it is `(cfgT 𝐔^Y)^{g'}` with
`g' = unitT g`, `id` at the determining points of the second setting (those in `τ(X̂)` are images of determining points,
the others carry the default `id`) (`hder_transported`).
* `Γ_map_iff_M`, `hder_transported`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths

variable {N : ℕ}

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

local notation "M" => minimalSeq G.T m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' m₁ mc Z' m hm' hmc'

/-- **A site of `X̂` lies in `Γ_i` of the minimal sequence iff its image does.** -/
theorem Γ_map_iff_M
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (i : ℕ) :
    (M).ef x ∈ (M).Γ i ↔ (M').ef (G.τ.map x) ∈ (M').Γ i := by
  have hΩi : (M).ef x ∈ (M).Ω i ↔ (M').ef (G.τ.map x) ∈ (M').Ω i :=
    G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX hx i
  have hΩi1 : (M).ef x ∈ (M).Ω (i + 1) ↔ (M').ef (G.τ.map x) ∈ (M').Ω (i + 1) :=
    G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX hx (i + 1)
  unfold SeqDom.Γ
  simp only [Set.mem_sdiff, Set.mem_inter_iff]
  by_cases hi : i ≤ m
  · have h1 : InLat G.T.L i x ↔ InLat G.T'.L i (G.τ.map x) := by
      have := G.inLat_ofs_iff (j := i) (by omega) (by omega) (by omega) hx 0
      rwa [show (0 : Fin 4 → ℤ) ∘ G.τ.σ.symm = 0 from rfl, GridMaps.ofs_zero, GridMaps.ofs_zero] at this
    have h2 := inLat_iff (M).Lpos (SequenceAverages.N0_eq (M)) (j := i) x
    have h3 := inLat_iff (M').Lpos (SequenceAverages.N0_eq (M')) (j := i) (G.τ.map x)
    have hT : (M).ef x ∈ (M).TL i ↔ (M').ef (G.τ.map x) ∈ (M').TL i := h2.symm.trans (h1.trans h3)
    rw [hΩi, hT, hΩi1]
  · have e : (M).Ω i = ∅ := minimalSeq_Ω_of_lt hm hmc (by omega)
    have e' : (M').Ω i = ∅ := minimalSeq_Ω_of_lt hm' hmc' (by omega)
    rw [e, e']
    simp

/-- **The derived minimiser at the transported data is a transform of the transported configuration by a
transformation which is `id` at the determining points** (see the module documentation). -/
theorem hder_transported [NeZero N]
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1)
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (UY : Config N (SequenceAverages.N0 G.T)) (g : Site (SequenceAverages.N0 G.T) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hg1 : ∀ y : BPt (M), g (crd G.T 0 y.val.2) = 1)
    (DM : Config N (SequenceAverages.N0 G.T)) (DM' : Config N (SequenceAverages.N0 G.T'))
    (hDM : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ → DM μ x = (UY.gauge g) μ x)
    (hDM' : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ → DM' (G.τ.σ μ) (G.τ.map x) = DM μ x) :
    ∃ g' : Site (SequenceAverages.N0 G.T') → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ y : BPt (M'), g' (crd G.T' 0 y.val.2) = 1) ∧
      ∀ μ x', x' ∈ bondsOf (G.T'.ef ⁻¹' Z') μ → DM' μ x' = ((G.cfgT UY).gauge g') μ x' := by
  refine ⟨G.unitT g, fun y' => ?_, fun μ x' hx' => ?_⟩
  · -- a determining point of the second setting in `τ(X̂)` is the image of one of the first
    by_cases h : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = crd G.T' 0 y'.val.2
    · obtain ⟨x, hx, hxe⟩ := h
      have hp : y'.val.2 ∈ (M').TL 0 := by
        have := y'.2.2
        exact SFBounds.T_zero_of_mem (M') this.1.2
      have hef : (M').ef (G.τ.map x) = y'.val.2 := by rw [hxe]; exact CoreLean.BlockFormDirichlet.LayerBump.ef_crd0 (M') hp
      have hΓ' : (M').ef (G.τ.map x) ∈ (M').Γ y'.val.1 := by rw [hef]; exact y'.2.2
      have hΓ := (G.Γ_map_iff_M hm hm' hmc hmc' Z Z' hΩ hΩX hmM hx.1 y'.val.1).2 hΓ'
      let y : BPt (M) := ⟨(y'.val.1, (M).ef x), by
        show y'.val.1 ≤ (M).k ∧ (M).ef x ∈ (M).Γ y'.val.1
        exact ⟨by have := y'.2.1; have e : (M').k = (M).k := G.hk; omega, hΓ⟩⟩
      have hy := hg1 y
      have ec : crd G.T 0 y.val.2 = x := crd_ef0 (S := M) x
      rw [ec] at hy
      rw [← hxe, unitT_map g hx.1, hy]
    · show G.τ.transport G.X 1 g (crd G.T' 0 y'.val.2) = 1
      unfold GridMap.transport
      rw [dif_neg h]
  · -- the bonds of `Z'` are the images of those of `Z`
    rw [← hZZ] at hx'
    obtain ⟨x, hx, rfl⟩ := hx'.1
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    have hxb : x ∈ bondsOf (G.T.ef ⁻¹' Z) μ := (supportBond_map_iff hZX (hZX hx) μ).1 (by rw [← hZZ] at *; exact hx')
    have hplus : G.τ.map (x + unit _ μ) = G.τ.map x + unit _ (G.τ.σ μ) := G.map_add_unitZ (hZX hxb.1) (hZX hxb.2)
    rw [hDM' μ x hxb, hDM μ x hxb]
    simp only [Config.gauge]
    rw [← hplus, cfgT_map UY (hZX hxb.1), unitT_map g (hZX hxb.1), unitT_map g (hZX hxb.2)]

end WGrid

end GridMaps
end CoreLean
