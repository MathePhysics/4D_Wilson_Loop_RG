module

public import CoreLean.ParamZ
public import CoreLean.GridDG31
public import CoreLean.LANormTransport
public import CoreLean.LACellEquiv

@[expose] public section

/-! # The sets `Z(σ)` under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the field with parameters lives on `Z(σ)`, the
union of the cubes `□̃⁴` of the cubes `□ ∈ 𝒟` with `□̃⁹ ⊂ Y(σ)`. When `Y(σ)` lies in `X`, `Y'(σ')` in `τ(X)`, and they
correspond on `X`, a cube of `𝒟` with `□̃⁹ ⊂ Y(σ)` is good, its image `τ□` is a good cube of `𝒟'` (`cm_good`) with
`(τ□)̃^a = τ(□̃^a)` (`mem_enl_map`, `enl_image'`), so `(τ□)̃⁹ ⊂ Y'(σ')`; and every cube of `𝒟'` with `□̃'⁹ ⊂ Y'(σ')` is
good and the image of a good cube (`preC_spec`). So the fine sites of `Z'(σ')` are the images of those of `Z(σ)`
(`zSigma_corr`).
* `enl_corr`, `zSigma_corr`, `ySigma_corr`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages

namespace WGrid

variable (G : WGrid)

/-- **The enlargement of the image of a good cube is the image of the enlargement**, for `a ≤ 19` with `□̃^a ⊂ X`. -/
lemma enl_corr {c : Cube G.T G.hM G.hR} (hc : G.Good c) {a : ℕ} (ha : a ≤ 19) (h : enl c a ⊆ G.X) :
    enl (G.cm c) a = G.τ.map '' enl c a := by
  have hlev := G.good_level hc
  have href := hc.2 (refSite_mem_enl c 9)
  have hci := hc.2 (ciSite_mem_enl c 9)
  have hsm : 2 * (a + 1) * G.T.L ^ (G.T.mM + (c.1 : ℕ)) ≤ SequenceAverages.N0 G.T := by
    have := G.hsm40
    show 2 * (a + 1) * G.S.L ^ (G.mw + (c.1 : ℕ)) ≤ SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC)
    have hPn : G.S.L ^ (G.mw + (c.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
    have h2 : 2 * (a + 1) * G.S.L ^ (G.mw + (c.1 : ℕ)) ≤ 40 * G.S.L ^ (G.mw + (c.1 : ℕ)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := G.τ.enl_image' G.hk G.hL rfl c (by omega) a h hsm hy
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (G.τ.mem_enl_map G.hk G.hL rfl c (by omega) href hci a (h hx)).1 hx

/-- **The fine sites of `Z'(σ')` are the images of those of `Z(σ)`** (see the module documentation). -/
theorem zSigma_corr (m n m' n' : ℕ) (Yc : Set (Tor (ellT G.T.L G.T.mT))) (Yc' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (σ : Set (Tor (ellT G.T.L G.T.mT))) (σ' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hYX : YSigma (S := G.T) m n Yc σ ⊆ G.X) (hYX' : YSigma (S := G.T') m' n' Yc' σ' ⊆ G.τ.map '' G.X)
    (hY : ∀ x ∈ G.X, G.τ.map x ∈ YSigma (S := G.T') m' n' Yc' σ' ↔ x ∈ YSigma (S := G.T) m n Yc σ) :
    G.τ.map '' (G.T.ef ⁻¹' ZSigma G.hD m n Yc σ) = G.T'.ef ⁻¹' ZSigma G.hD' m' n' Yc' σ' := by
  ext y
  constructor
  · rintro ⟨x, ⟨q, hqD, hq9, x₀, hx₀, hx₀x⟩, rfl⟩
    have hx₀x' : x₀ = x := ef_inj hx₀x
    subst hx₀x'
    have hg : G.Good q := ⟨hqD, hq9.trans hYX⟩
    have hg' := G.cm_good hg
    refine ⟨G.cm q, hg'.1, ?_, G.τ.map x₀, ?_, rfl⟩
    · rw [G.enl_corr hg (by norm_num) hg.2]
      rintro _ ⟨x', hx', rfl⟩
      exact (hY x' (hg.2 hx')).2 (hq9 hx')
    · rw [G.enl_corr hg (by norm_num) (fun z hz => hg.2 (enl_mono q (by norm_num) hz))]
      exact ⟨x₀, hx₀, rfl⟩
  · rintro ⟨q', hqD', hq9', y₀, hy₀, hy₀y⟩
    have hy₀y' : y₀ = y := ef_inj hy₀y
    subst hy₀y'
    have hg' : G.Good' q' := ⟨hqD', hq9'.trans hYX'⟩
    obtain ⟨hcm, hg⟩ := G.preC_spec hg'
    set q := G.preC q'
    rw [← hcm, G.enl_corr hg (by norm_num) (fun z hz => hg.2 (enl_mono q (by norm_num) hz))] at hy₀
    obtain ⟨x, hx, rfl⟩ := hy₀
    refine ⟨x, ⟨q, hg.1, fun z hz => ?_, x, hx, rfl⟩, rfl⟩
    have hz' : G.τ.map z ∈ enl q' 9 := by
      rw [← hcm, G.enl_corr hg (by norm_num) hg.2]
      exact ⟨z, hz, rfl⟩
    exact (hY z (hg.2 hz)).1 (hq9' hz')

/-- **The sets `Y(σ)` correspond** on `X` for corresponding centres `Y_c` and the image cells. -/
lemma ySigma_corr (m n : ℕ) (Yc : Set (Tor (ellT G.T.L G.T.mT))) (Yc' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (σ : Finset (Tor (ellT G.T.L G.T.mT)))
    (hσ : ∀ c ∈ σ, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n) ∧ crd G.T 0 c ∈ G.X)
    (hYc : ∀ x ∈ G.X, G.T'.ef (G.τ.map x) ∈ Yc' ↔ G.T.ef x ∈ Yc) :
    ∀ x ∈ G.X, G.τ.map x ∈ YSigma (S := G.T') m n Yc' (G.cellImage σ : Set (Tor (ellT G.T'.L G.T'.mT))) ↔
      x ∈ YSigma (S := G.T) m n Yc (σ : Set (Tor (ellT G.T.L G.T.mT))) := by
  intro x hx
  have hps : piSide (S := G.T') m n = piSide (S := G.T) m n := by
    rw [piSide_eq_a0, piSide_eq_a0, a0_eq_real]
    have hL : G.T'.L = G.T.L := G.hL
    rw [hL]
  simp only [YSigma, Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Finset.mem_coe, exists_prop]
  rw [hYc x hx]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c', hc', hxc⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    exact ⟨c, hc, (G.mem_cell_map (hσ c hc).1 (hσ c hc).2 hx _).1 (by rw [← hps]; exact hxc)⟩
  · rintro ⟨c, hc, hxc⟩
    exact ⟨G.cellMap c, Finset.mem_image_of_mem _ hc,
      by rw [hps]; exact (G.mem_cell_map (hσ c hc).1 (hσ c hc).2 hx _).2 hxc⟩


end WGrid
end GridMaps
end CoreLean
