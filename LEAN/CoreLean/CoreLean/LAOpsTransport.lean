module

public import CoreLean.ParamFieldP
public import CoreLean.LAFieldCongrLocal
public import CoreLean.LASpaceTransport
public import CoreLean.LAOpParamTransport

@[expose] public section

/-! # The operators of the triple with parameters under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "the operators with parameters supported in `Y₀`
are sums over walks with `X⁺(ω) ⊂ Y^∼ ⊂ Z`, carried by Lemma `lem:walk-locality`". The operators `H(s)`, `H₀(s)`, `G̃(s)`
of the triple on `Z` (`paramTripleOps`) are determined by the operators with parameters of the three families
(`paramTripleOps_spec`); so when these are carried — the operator at the transported rows (`zRowMap`, whose extension by
zero is the transport `transportD` of the extension, `extRows_zRowMap`) or at the transported source is the transport of
the operator — the operators of the triple are carried (`paramTripleOps_transport`). The operators with parameters are
carried by `opParam_transport` for families related by the grid map, with the transport `transportF1L` of the forms on
`X`, which agrees with the transport on `𝐞⁻¹Z` on the forms supported there (`transportF1_supp`):
`opParam_rows_transport`, `opParam_src_transport`.
* `transportF1L`, `extRows_zRowMap`, `transportF1_supp`, `paramTripleOps_transport`, `opParam_rows_transport`,
  `opParam_src_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}
  {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))}

variable (G) in
/-- **The transport of the `1`-forms on `Y`** as a continuous linear map. -/
def transportF1L (Y : Set (Site (SequenceAverages.N0 G.T))) :
    Form1 N (SequenceAverages.N0 G.T) →L[ℂ] Form1 N (SequenceAverages.N0 G.T') :=
  LinearMap.toContinuousLinearMap
    { toFun := G.τ.transportF1 Y
      map_add' := fun A B => funext fun μ => (G.τ.transportL Y).map_add (A (G.τ.σ.symm μ)) (B (G.τ.σ.symm μ))
      map_smul' := fun c A => funext fun μ => (G.τ.transportL Y).map_smul c (A (G.τ.σ.symm μ)) }

lemma transportF1L_apply (Y : Set (Site (SequenceAverages.N0 G.T))) (A : Form1 N (SequenceAverages.N0 G.T)) :
    G.transportF1L Y A = G.τ.transportF1 Y A := rfl

variable (G) in
/-- **The transport of the sources** `(K, ψ, p)` on `Y` as a continuous linear map. -/
def transportSrcL (Y : Set (Site (SequenceAverages.N0 G.T))) :
    (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) × Form1 N (SequenceAverages.N0 G.T)) →L[ℂ]
      (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T')) :=
  LinearMap.toContinuousLinearMap
    { toFun := G.τ.transportSrc Y
      map_add' := fun p q => by
        simp only [GridMap.transportSrc, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
        rfl
      map_smul' := fun c p => by
        simp only [GridMap.transportSrc, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply]
        rfl }

lemma transportSrcL_zero_zero (Y : Set (Site (SequenceAverages.N0 G.T))) (g : Form1 N (SequenceAverages.N0 G.T)) :
    G.transportSrcL Y ((0 : Form2 N (SequenceAverages.N0 G.T)), (0 : Form0 N (SequenceAverages.N0 G.T)), g) =
      ((0 : Form2 N (SequenceAverages.N0 G.T')), (0 : Form0 N (SequenceAverages.N0 G.T')), G.τ.transportF1 Y g) := by
  show G.τ.transportSrc Y (0, 0, g) = _
  unfold GridMap.transportSrc
  simp only [Pi.zero_apply, map_zero]
  rfl

/-- **The extension by zero of the transported rows** is the transport of the extension. -/
lemma extRows_zRowMap (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (ν : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ) :
    extRows Z' (zRowMap (Z' := Z') ν) = G.transportD (extRows Z ν) := by
  classical
  funext c'
  unfold extRows
  by_cases hc' : c' ∈ retainedTripleSetRows (S := G.T') Z'
  · rw [dite_cond_eq_true (eq_true hc')]
    rfl
  · rw [dite_cond_eq_false (eq_false hc')]
    by_cases hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
    · obtain ⟨c, hc, rfl⟩ := hex
      rw [G.transportD_map]
      have hcZ : c ∉ retainedTripleSetRows (S := G.T) Z := fun h =>
        hc' (lbMap_mem_rows hZX hZZ ⟨c, h⟩ hc)
      rw [dite_cond_eq_false (eq_false hcZ)]
    · exact (G.transportD_nmem _ hex).symm

/-- **On the forms supported on `𝐞⁻¹Z`** the transports on `X` and on `𝐞⁻¹Z` agree. -/
lemma transportF1_supp (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (B : Form1 N (SequenceAverages.N0 G.T))
    (hB : ∀ μ x, x ∉ G.T.ef ⁻¹' Z → B μ x = 0) :
    G.τ.transportF1 G.X B = G.τ.transportF1 (G.T.ef ⁻¹' Z) B := by
  classical
  funext μ y
  show G.τ.transportL G.X (B (G.τ.σ.symm μ)) y = G.τ.transportL (G.T.ef ⁻¹' Z) (B (G.τ.σ.symm μ)) y
  by_cases hex : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hxX, -⟩, rfl⟩ := hex
    rw [G.τ.transportL_map_mem _ hxX hxX]
    by_cases hxZ : x ∈ G.T.ef ⁻¹' Z
    · rw [G.τ.transportL_map_mem _ hxX hxZ]
    · rw [G.τ.transportL_map_nmem _ hxX hxZ, hB _ x hxZ]
  · rw [G.τ.transportL_nmem _ hex, G.τ.transportL_nmem]
    rintro ⟨x, ⟨-, hxX⟩, hxy⟩
    exact hex ⟨x, ⟨hxX, hxX⟩, hxy⟩

/-- An element of the supported space of `Z` vanishes off `𝐞⁻¹Z`. -/
lemma space_vanish (hG : GG.LieInput) (B : retainedTripleFineSpace (S := G.T) hG Z) :
    ∀ μ x, x ∉ G.T.ef ⁻¹' Z → B.val μ x = 0 := fun _ _ hx =>
  WalkLocal.space_val_eq_zero (S := G.T) hG B (fun h => hx h.1)

section Ops

variable {RW : ℕ} {ΩD : Set (Tor (ellT G.T.L G.T.mT))} {ΩD' : Set (Tor (ellT G.T'.L G.T'.mT))}
  {hD : GridDirichlet G.T G.hM G.hR ΩD} {hD' : GridDirichlet G.T' G.hM' G.hR' ΩD'}
  {IH I0 IT IH' I0' IT' : Type}
  {ωH : IH → RWalk hD RW} {KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T)}
  {ω0 : I0 → RWalk hD RW} {K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T)}
  {ωT : IT → RWalk hD RW}
  {KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
    Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T)}
  {ωH' : IH' → RWalk hD' RW}
  {KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T')}
  {ω0' : I0' → RWalk hD' RW}
  {K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T')}
  {ωT' : IT' → RWalk hD' RW}
  {KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
    Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T')}

/-- **The operators of the triple are carried** (see the module documentation). -/
theorem paramTripleOps_transport (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') (m n m' n' : ℕ) (Yc : Set (Tor (ellT G.T.L G.T.mT)))
    (Yc' : Set (Tor (ellT G.T'.L G.T'.mT))) (s : Tor (ellT G.T.L G.T.mT) → ℂ) (s' : Tor (ellT G.T'.L G.T'.mT) → ℂ)
    (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (hex : ∃ op : RetainedTripleSetOperators (S := G.T) hG Z,
      (∀ ν, (op.H ν).val = opParam m n Yc ωH KH s Φ (extRows Z ν)) ∧
      (∀ ν, (op.H₀ ν).val = opParam m n Yc ω0 K0 s Φ (extRows Z ν)) ∧
      (∀ g, (op.green g).val = opParam m n Yc ωT KT s Φ (0, 0, g.val)))
    (hex' : ∃ op : RetainedTripleSetOperators (S := G.T') hG Z',
      (∀ ν, (op.H ν).val = opParam m' n' Yc' ωH' KH' s' Φ' (extRows Z' ν)) ∧
      (∀ ν, (op.H₀ ν).val = opParam m' n' Yc' ω0' K0' s' Φ' (extRows Z' ν)) ∧
      (∀ g, (op.green g).val = opParam m' n' Yc' ωT' KT' s' Φ' (0, 0, g.val)))
    (hHt : ∀ ν, opParam m' n' Yc' ωH' KH' s' Φ' (extRows Z' (zRowMap (Z' := Z') ν)) =
      G.τ.transportF1 (G.T.ef ⁻¹' Z) (opParam m n Yc ωH KH s Φ (extRows Z ν)))
    (h0t : ∀ ν, opParam m' n' Yc' ω0' K0' s' Φ' (extRows Z' (zRowMap (Z' := Z') ν)) =
      G.τ.transportF1 (G.T.ef ⁻¹' Z) (opParam m n Yc ω0 K0 s Φ (extRows Z ν)))
    (hTt : ∀ g : retainedTripleFineSpace (S := G.T) hG Z,
      opParam m' n' Yc' ωT' KT' s' Φ' (0, 0, (spaceMap hG hZX hZZ g).val) =
        G.τ.transportF1 (G.T.ef ⁻¹' Z) (opParam m n Yc ωT KT s Φ (0, 0, g.val))) :
    (∀ ν, (paramTripleOps hG Z' m' n' Yc' ωH' KH' ω0' K0' ωT' KT' s' Φ').H (zRowMap (Z' := Z') ν) =
      spaceMap hG hZX hZZ ((paramTripleOps hG Z m n Yc ωH KH ω0 K0 ωT KT s Φ).H ν)) ∧
    (∀ ν, (paramTripleOps hG Z' m' n' Yc' ωH' KH' ω0' K0' ωT' KT' s' Φ').H₀ (zRowMap (Z' := Z') ν) =
      spaceMap hG hZX hZZ ((paramTripleOps hG Z m n Yc ωH KH ω0 K0 ωT KT s Φ).H₀ ν)) ∧
    (∀ g, (paramTripleOps hG Z' m' n' Yc' ωH' KH' ω0' K0' ωT' KT' s' Φ').green (spaceMap hG hZX hZZ g) =
      spaceMap hG hZX hZZ ((paramTripleOps hG Z m n Yc ωH KH ω0 K0 ωT KT s Φ).green g)) := by
  obtain ⟨sH, s0, sT⟩ := paramTripleOps_spec hex
  obtain ⟨sH', s0', sT'⟩ := paramTripleOps_spec hex'
  refine ⟨fun ν => Subtype.ext ?_, fun ν => Subtype.ext ?_, fun g => Subtype.ext ?_⟩
  · rw [sH', spaceMap_val, sH, hHt]
  · rw [s0', spaceMap_val, s0, h0t]
  · rw [sT', hTt, spaceMap_val, sT]

/-- **An operator with parameters of a family on the rows is carried**: `opParam_transport` with the transport
`transportD` of the data and `transportF1L` of the forms, at the transported rows, for values supported on `𝐞⁻¹Z`. -/
theorem opParam_rows_transport (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {supp : RWalk hD RW → Set (Site (SequenceAverages.N0 G.T))}
    {supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 G.T'))} {I I' : Type}
    {ω : I → RWalk hD RW} {K : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T)}
    {ω' : I' → RWalk hD' RW}
    {K' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T')}
    (h : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 supp supp' ω K ω' K')
    (m m' n' : ℕ) (Yc : Set (Tor (ellT G.T.L G.T.mT))) (Yc' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (s : Tor (ellT G.T.L G.T.mT) → ℂ) (s' : Tor (ellT G.T'.L G.T'.mT) → ℂ)
    (hsupp : ∀ ι, walkParam m n' Yc s (ω ι) ≠ 0 → supp (ω ι) ⊆ G.X)
    (hsupp' : ∀ ι', walkParam m' n' Yc' s' (ω' ι') ≠ 0 → supp' (ω' ι') ⊆ G.τ.map '' G.X)
    (hpar : ∀ (w : RWalk hD RW) (w' : RWalk hD' RW), supp w ⊆ G.X → WalkImage G.τ G.hk w w' →
      walkParam m' n' Yc' s' w' = walkParam m n' Yc s w)
    (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (hadm : ∀ ι, walkParam m n' Yc s (ω ι) ≠ 0 → WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ)
    (hEq : ∀ ι, walkParam m n' Yc s (ω ι) ≠ 0 → G.τ.QuadCorr (ω ι).X Φ Φ')
    (ν : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ)
    (hsum : Summable fun ι => walkParam m n' Yc s (ω ι) • K ι Φ (extRows Z ν))
    (hval : ∀ μ x, x ∉ G.T.ef ⁻¹' Z → opParam m n' Yc ω K s Φ (extRows Z ν) μ x = 0) :
    opParam m' n' Yc' ω' K' s' Φ' (extRows Z' (zRowMap (Z' := Z') ν)) =
      G.τ.transportF1 (G.T.ef ⁻¹' Z) (opParam m n' Yc ω K s Φ (extRows Z ν)) := by
  rw [extRows_zRowMap hZX hZZ, opParam_transport G.τ G.hk G.transportD (G.transportF1L G.X) h m m' n' Yc Yc' s s'
    hsupp hsupp' hpar Φ Φ' hadm hEq _ hsum, transportF1L_apply, transportF1_supp hZX _ hval]

/-- **An operator with parameters of a family on the sources is carried** at the sources `(0, 0, g)` with `g` supported
on `𝐞⁻¹Z`. -/
theorem opParam_src_transport (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {supp : RWalk hD RW → Set (Site (SequenceAverages.N0 G.T))}
    {supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 G.T'))} {I I' : Type}
    {ω : I → RWalk hD RW}
    {K : I → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T)}
    {ω' : I' → RWalk hD' RW}
    {K' : I' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T')}
    (h : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) 𝔔 supp supp' ω K ω' K')
    (m m' n' : ℕ) (Yc : Set (Tor (ellT G.T.L G.T.mT))) (Yc' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (s : Tor (ellT G.T.L G.T.mT) → ℂ) (s' : Tor (ellT G.T'.L G.T'.mT) → ℂ)
    (hsupp : ∀ ι, walkParam m n' Yc s (ω ι) ≠ 0 → supp (ω ι) ⊆ G.X)
    (hsupp' : ∀ ι', walkParam m' n' Yc' s' (ω' ι') ≠ 0 → supp' (ω' ι') ⊆ G.τ.map '' G.X)
    (hpar : ∀ (w : RWalk hD RW) (w' : RWalk hD' RW), supp w ⊆ G.X → WalkImage G.τ G.hk w w' →
      walkParam m' n' Yc' s' w' = walkParam m n' Yc s w)
    (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (hadm : ∀ ι, walkParam m n' Yc s (ω ι) ≠ 0 → WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ)
    (hEq : ∀ ι, walkParam m n' Yc s (ω ι) ≠ 0 → G.τ.QuadCorr (ω ι).X Φ Φ')
    (g : retainedTripleFineSpace (S := G.T) hG Z)
    (hsum : Summable fun ι => walkParam m n' Yc s (ω ι) • K ι Φ (0, 0, g.val))
    (hval : ∀ μ x, x ∉ G.T.ef ⁻¹' Z → opParam m n' Yc ω K s Φ (0, 0, g.val) μ x = 0) :
    opParam m' n' Yc' ω' K' s' Φ' (0, 0, (spaceMap hG hZX hZZ g).val) =
      G.τ.transportF1 (G.T.ef ⁻¹' Z) (opParam m n' Yc ω K s Φ (0, 0, g.val)) := by
  have e : ((0 : Form2 N (SequenceAverages.N0 G.T')), (0 : Form0 N (SequenceAverages.N0 G.T')),
      (spaceMap hG hZX hZZ g).val) = G.transportSrcL G.X (0, 0, g.val) := by
    rw [transportSrcL_zero_zero, spaceMap_val, transportF1_supp hZX _ (space_vanish hG g)]
  rw [e, opParam_transport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) h m m' n' Yc Yc' s s'
    hsupp hsupp' hpar Φ Φ' hadm hEq _ hsum, transportF1L_apply, transportF1_supp hZX _ hval]

end Ops

end WGrid
end GridMaps
end CoreLean
