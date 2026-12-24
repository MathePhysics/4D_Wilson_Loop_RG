module

public import CoreLean.ParamLocH
public import CoreLean.ParamLocN
public import CoreLean.LAPotTransport
public import CoreLean.LAGradTransport

@[expose] public section

/-! # The operator `Δ^{(2)}` of the triple under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps. The value of the compressed operator `Δ^{(2)}`
of the triple at a bond of `Z` is determined by its pairings with the single forms `δ_{μ,z}W`, `W ∈ 𝔤^c`, at the bond
(`proj_eq`), and these are the symmetrised values `β(x, δ_{μ,z}W)`, `β(δ_{μ,z}W, x)` of the bilinear form
`β(x, y) = 2⟨H𝖢^{(2)}(x, y), J⟩` (`symOp_spec`). The transport of a single form at a bond of `Z` is the single form at
the image bond (`spaceMap_single`); the quadratic rows of transported supported forms are the transported rows
(`quadratic_transport`), the lifts of transported rows are the transported lifts, and their pairings with currents
agreeing on `𝐞⁻¹Z` agree (`pairForm1_carried`). So the compressed values agree at corresponding bonds
(`quadOp_transport`).
* `pairForm1_carried`, `spaceMap_single`, `quadOp_transport`. -/

open scoped Classical Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths ConcretePairing PairConcrete

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}
  {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))}

/-- **The pairing `pairForm1` of a carried form** with forms which agree at the sites of `𝐞⁻¹Z` and their images. -/
lemma pairForm1_carried (a : ℂ) (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {A B : Form1 N (SequenceAverages.N0 G.T)}
    {A' B' : Form1 N (SequenceAverages.N0 G.T')} (hA : G.Carried Z A A')
    (hB : ∀ x ∈ G.T.ef ⁻¹' Z, ∀ μ, B' (G.τ.σ μ) (G.τ.map x) = B μ x) :
    pairForm1 a A' B' = pairForm1 a A B := by
  rw [pairForm1_apply', pairForm1_apply']
  refine (Equiv.sum_comp G.τ.σ _).symm.trans (Finset.sum_congr rfl fun μ _ => ?_)
  rw [wpair_apply, wpair_apply]
  refine G.sum_transport hZX (fun x => a ^ 4 * ntr (A μ x * B μ x))
    (fun y => a ^ 4 * ntr (A' (G.τ.σ μ) y * B' (G.τ.σ μ) y))
    (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
  · by_contra hc
    apply hx
    rw [hA.2.2 μ x hc, zero_mul]
    simp [ntr]
  · have h : A' (G.τ.σ μ) y ≠ 0 := by
      intro h0; apply hy; rw [h0, zero_mul]; simp [ntr]
    obtain ⟨z, hz, rfl⟩ := hA.2.1 (G.τ.σ μ) y h
    exact ⟨z, hz, rfl⟩
  · show a ^ 4 * ntr (A' (G.τ.σ μ) (G.τ.map x) * B' (G.τ.σ μ) (G.τ.map x)) = a ^ 4 * ntr (A μ x * B μ x)
    rw [hA.1 x (hZX hx) μ, hB x hx μ]

/-- **The transport of a single form at a bond of `Z`** is the single form at the image bond. -/
lemma spaceMap_single (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') {μ : Fin 4} {z : Site (SequenceAverages.N0 G.T)}
    (hz : z ∈ G.T.ef ⁻¹' Z) {W : Matrix (Fin N) (Fin N) ℂ} (hW : single1 μ z W ∈ retainedTripleFineSpace (S := G.T) hG Z) :
    (spaceMap hG hZX hZZ ⟨single1 μ z W, hW⟩).val = single1 (G.τ.σ μ) (G.τ.map z) W := by
  funext ν y
  by_cases hex : ∃ x, x ∈ G.T.ef ⁻¹' Z ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hxZ, hxX⟩, rfl⟩ := hex
    obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν
    rw [spaceMap_apply hG hZX hZZ _ ν hxZ]
    show single1 μ z W ν x = single1 (G.τ.σ μ) (G.τ.map z) W (G.τ.σ ν) (G.τ.map x)
    have hiff : G.τ.map x = G.τ.map z ↔ x = z := ⟨fun h => G.τ.injOn hxX (hZX hz) h, fun h => by rw [h]⟩
    unfold single1
    by_cases hν : ν = μ
    · subst hν
      simp only [Pi.single_eq_same, Pi.single_apply, hiff]
    · simp only [Pi.single_eq_of_ne hν, Pi.single_eq_of_ne (G.τ.σ.injective.ne hν), Pi.zero_apply]
  · rw [spaceMap_apply_nmem hG hZX hZZ _ ν hex]
    have hne : y ≠ G.τ.map z := fun h => hex ⟨z, ⟨hz, hZX hz⟩, h.symm⟩
    unfold single1
    by_cases hν : ν = G.τ.σ μ
    · subst hν
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne]
    · simp only [Pi.single_eq_of_ne hν, Pi.zero_apply]

/-- **The compressed operator `Δ^{(2)}` at a transported supported form is the transported value** (see the module
documentation). -/
theorem quadOp_transport (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')}
    (hrow : ∀ c : retainedTripleSetRows (S := G.T) Z, ∃ q, G.CubeOK V V' q ∧ G.NearB q c.val)
    {J : Form1 N (SequenceAverages.N0 G.T)} {J' : Form1 N (SequenceAverages.N0 G.T')}
    (hJ : ∀ x ∈ G.T.ef ⁻¹' Z, ∀ μ, J' (G.τ.σ μ) (G.τ.map x) = J μ x)
    {op : RetainedTripleSetOperators (S := G.T) hG Z} {op' : RetainedTripleSetOperators (S := G.T') hG Z'}
    (hH : ∀ ν, op'.H (zRowMap (Z' := Z') ν) = spaceMap hG hZX hZZ (op.H ν))
    (Ab : retainedTripleFineSpace (S := G.T) hG Z) :
    retainedTripleCompress (S := G.T') hG Z' (retainedTripleSetQuadraticOperator (S := G.T') hG Z' V' J' op'
      (spaceMap hG hZX hZZ Ab).val) =
      spaceMap hG hZX hZZ (retainedTripleCompress (S := G.T) hG Z
        (retainedTripleSetQuadraticOperator (S := G.T) hG Z V J op Ab.val)) := by
  -- the lifts of transported rows are the transported lifts, and pair with the currents alike
  have hlift : ∀ ν, pairForm1 (aC G.T') (retainedTripleSetLift (S := G.T') hG Z' op' (zRowMap (Z' := Z') ν)) J' =
      pairForm1 (aC G.T) (retainedTripleSetLift (S := G.T) hG Z op ν) J := fun ν => by
    have hL : retainedTripleSetLift (S := G.T') hG Z' op' (zRowMap (Z' := Z') ν) =
        (spaceMap hG hZX hZZ (op.H (piFun hG _ ν))).val := by
      show (op'.H (piFun hG _ (zRowMap (Z' := Z') ν))).val = _
      rw [piFun_zRowMap hG hZX hZZ, hH]
    rw [hL, G.aC_eq]
    exact pairForm1_carried _ hZX (carried_spaceMap hG hZX hZZ _) hJ
  -- the bilinear forms at single forms at a bond of `Z` and at its image
  have hβ : ∀ {μ : Fin 4} {z : Site (SequenceAverages.N0 G.T)} (hz : z ∈ bondsOf (G.T.ef ⁻¹' Z) μ)
      {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ GG.lieC),
      tripleSetQuadBilin (S := G.T') hG Z' V' J' op' (spaceMap hG hZX hZZ Ab).val (single1 (G.τ.σ μ) (G.τ.map z) W) =
        tripleSetQuadBilin (S := G.T) hG Z V J op Ab.val (single1 μ z W) ∧
      tripleSetQuadBilin (S := G.T') hG Z' V' J' op' (single1 (G.τ.σ μ) (G.τ.map z) W) (spaceMap hG hZX hZZ Ab).val =
        tripleSetQuadBilin (S := G.T) hG Z V J op (single1 μ z W) Ab.val := by
    intro μ z hz W hW
    have hs := WalkFamilies.single1_mem_space (S := G.T) hG Z hz hW
    have he := spaceMap_single hG hZX hZZ hz.1 hs
    rw [tripleSetQuadBilin_apply, tripleSetQuadBilin_apply, tripleSetQuadBilin_apply, tripleSetQuadBilin_apply,
      ← he, quadratic_transport hG hZX hZZ hrow Ab ⟨_, hs⟩, quadratic_transport hG hZX hZZ hrow ⟨_, hs⟩ Ab,
      hlift, hlift]
    exact ⟨rfl, rfl⟩
  -- the pairing of `Δ^{(2)}` with a single form is the symmetrised bilinear form
  have hpair : ∀ (S : SeqDom) (Zs : Set (Tor (ellT S.L S.mT))) (V₀ : Config N (SequenceAverages.N0 S))
      (J₀ : Form1 N (SequenceAverages.N0 S)) (op₀ : RetainedTripleSetOperators (S := S) hG Zs)
      (y : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (z : Site (SequenceAverages.N0 S))
      (W : Matrix (Fin N) (Fin N) ℂ),
      (aC S) ^ 4 * ntr (Wᴴ * retainedTripleSetQuadraticOperator (S := S) hG Zs V₀ J₀ op₀ y μ z) =
        (2 : ℂ)⁻¹ * (tripleSetQuadBilin (S := S) hG Zs V₀ J₀ op₀ y (single1 μ z Wᴴ) +
          tripleSetQuadBilin (S := S) hG Zs V₀ J₀ op₀ (single1 μ z Wᴴ) y) := fun S Zs V₀ J₀ op₀ y μ z W => by
    rw [← WalkFamilies.pairForm1_single (S := S), pairForm1_symm, tripleSetQuadOp_eq, symOp_spec]
  set x' := (spaceMap hG hZX hZZ Ab).val with hx'
  set Q' := retainedTripleSetQuadraticOperator (S := G.T') hG Z' V' J' op' x' with hQ'
  set Q := retainedTripleSetQuadraticOperator (S := G.T) hG Z V J op Ab.val with hQ
  have hval : ∀ {μ : Fin 4} {z : Site (SequenceAverages.N0 G.T)}, z ∈ bondsOf (G.T.ef ⁻¹' Z) μ →
      piProj hG (Q' (G.τ.σ μ) (G.τ.map z)) = piProj hG (Q μ z) := by
    intro μ z hz
    refine proj_eq hG (proj_mem hG _) fun W hW => ?_
    have hWs : Wᴴ ∈ GG.lieC := GaugeGroup.conjTranspose_mem_lieC hW
    have ho := proj_orth hG (Q μ z) hW
    have h4 : (aC G.T) ^ 4 ≠ 0 := pow_ne_zero 4 (aC_ne G.T)
    have heq : ntr (Wᴴ * Q' (G.τ.σ μ) (G.τ.map z)) = ntr (Wᴴ * Q μ z) := by
      apply mul_left_cancel₀ h4
      calc (aC G.T) ^ 4 * ntr (Wᴴ * Q' (G.τ.σ μ) (G.τ.map z)) = (aC G.T') ^ 4 * ntr (Wᴴ * Q' (G.τ.σ μ) (G.τ.map z)) := by
            rw [G.aC_eq]
        _ = (2 : ℂ)⁻¹ * (tripleSetQuadBilin (S := G.T') hG Z' V' J' op' x' (single1 (G.τ.σ μ) (G.τ.map z) Wᴴ) +
              tripleSetQuadBilin (S := G.T') hG Z' V' J' op' (single1 (G.τ.σ μ) (G.τ.map z) Wᴴ) x') :=
            hpair G.T' Z' V' J' op' x' (G.τ.σ μ) (G.τ.map z) W
        _ = (2 : ℂ)⁻¹ * (tripleSetQuadBilin (S := G.T) hG Z V J op Ab.val (single1 μ z Wᴴ) +
              tripleSetQuadBilin (S := G.T) hG Z V J op (single1 μ z Wᴴ) Ab.val) := by
            rw [(hβ hz hWs).1, (hβ hz hWs).2]
        _ = (aC G.T) ^ 4 * ntr (Wᴴ * Q μ z) := (hpair G.T Z V J op Ab.val μ z W).symm
    rw [Matrix.mul_sub, ntr_sub, heq, ← ntr_sub, ← Matrix.mul_sub]
    exact ho
  have hc' : (retainedTripleCompress (S := G.T') hG Z' Q').val = piF1 hG (G.T'.ef ⁻¹' Z') Q' := rfl
  have hc : (retainedTripleCompress (S := G.T) hG Z Q).val = piF1 hG (G.T.ef ⁻¹' Z) Q := rfl
  apply Subtype.ext
  rw [spaceMap_val, hc', hc]
  funext μ y
  by_cases hex : ∃ x, x ∈ G.T.ef ⁻¹' Z ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hxZ, hxX⟩, rfl⟩ := hex
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    rw [transportF1_apply_map hxX hxZ]
    by_cases hb : x ∈ bondsOf (G.T.ef ⁻¹' Z) μ
    · rw [piF1_apply_mem hG ((bondsOf_map_iff hZX hZZ hxX μ).2 hb), piF1_apply_mem hG hb]
      exact hval hb
    · rw [piF1_apply_nmem hG (fun h => hb ((bondsOf_map_iff hZX hZZ hxX μ).1 h)), piF1_apply_nmem hG hb]
  · rw [transportF1_apply_nmem hex]
    refine piF1_apply_nmem hG fun hb => ?_
    obtain ⟨x, hxZ, hxy⟩ := exists_of_mem_Z' hZZ hb.1
    exact hex ⟨x, ⟨hxZ, hZX hxZ⟩, hxy⟩

end WGrid
end GridMaps
end CoreLean
