module

public import CoreLean.US8h
public import CoreLean.GridMW2
public import CoreLean.GridUJ3

@[expose] public section

/-! # The family of the currents `𝒥_κ` of `lem:unit-second-entry` under grid maps

The term of `𝒥` of an index `κ` of `(𝒯_κ)` is the current with the datum `w = 𝒯_κ` applied to the second entries of
the quadruple restricted to `□̃_m^{r_m+4}` of the last cube (`jTerm`), on the doubled walk. The restriction of a
quadruple related to the transport of another is the transport of the restriction (`secondRest_transport`); the data
`w` vanish off the bonds with their initial site in `□̃_0⁰` of the first cube, which has `CubeOK`; so the family is
transported with `(𝒯_κ)`, by `jop_tr` (`famTransport_jTerm`), as the family `Δ^{(2)}` (`famTransport_delta`).
* `WGrid.famTransport_jTerm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages

variable {N : ℕ} [NeZero N]

namespace WGrid

variable (G : WGrid)

/-- **`eq:walk-locality` for the family of the currents `𝒥_κ`** (`jTerm` on the doubled walks) from the family
`(𝒯_κ)`, whose data vanish off the bonds with their initial site in `□̃_0⁰` of the first cube, for `h ≥ 2` and
`2(R_W + 10)L^{m_w+n} ≤ N₀`. -/
theorem famTransport_jTerm (hL5 : 2 ≤ hS G.T) {RW : ℕ} {I I' : Type*} {ω : I → RWalk G.hD RW}
    {ω' : I' → RWalk G.hD' RW}
    {K : I → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {K' : I' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hbO : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
      RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) ↔ RetainedUnit.FromBO G.S G.n c)
    (hT : FamTransport G.τ G.hk (G.τ.transportSrc G.X) G.transportD 𝔔 (fun w => w.X) (fun w => w.X) ω K ω' K')
    (hsupp : ∀ ι Φ s (c : LBond G.T), WalkFamilies.cm c ∉ enl (ω ι).first.1 0 → K ι Φ s c = 0) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun w => w.X) (fun w => w.X) (fun ι => (ω ι).double)
      (fun ι Φ => jTerm G.mw G.hmw G.hC (ω ι) (K ι) Φ) (fun ι => (ω' ι).double)
      (fun ι Φ => jTerm G.mw G.hmw' G.hC' (ω' ι) (K' ι) Φ) := by
  obtain ⟨e, he⟩ := hT
  let a : {ι // (ω ι).double.X ⊆ G.X} ≃ {ι // (ω ι).X ⊆ G.X} :=
    Equiv.subtypeEquivRight fun ι => by rw [CoreLean.WalkFamilies.RWalk.double_X]
  let a' : {ι' // (ω' ι').double.X ⊆ G.τ.map '' G.X} ≃ {ι' // (ω' ι').X ⊆ G.τ.map '' G.X} :=
    Equiv.subtypeEquivRight fun ι => by rw [CoreLean.WalkFamilies.RWalk.double_X]
  refine ⟨(a.trans e).trans a'.symm, fun ι => ⟨walkImage_double (he (a ι)).1, fun Φ Φ' hΦ hE f => ?_⟩⟩
  obtain ⟨hW₀, hK⟩ := he (a ι)
  have hW : WalkImage G.τ G.hk (ω ι.1) (ω' (e (a ι)).1) := hW₀
  have hXι : (ω ι.1).X ⊆ G.X := (a ι).2
  rw [CoreLean.WalkFamilies.RWalk.double_X] at hΦ hE
  show jTerm G.mw G.hmw' G.hC' (ω' (e (a ι)).1) (K' (e (a ι)).1) Φ' (G.transportD f) =
    G.transportD (jTerm G.mw G.hmw G.hC (ω ι.1) (K ι.1) Φ f)
  -- the cubes of the walk are good
  have hgood : ∀ c ∈ (ω ι.1).cubes, G.Good c.1 ∧ enl c.1 (c.2 + 9) ⊆ (ω ι.1).X := fun c hc => by
    have hsub : enl c.1 (c.2 + 9) ⊆ (ω ι.1).X := fun x hx => Set.mem_iUnion₂.2 ⟨c, hc, hx⟩
    exact ⟨⟨((ω ι.1).mem c hc).1, fun x hx => hXι (hsub (enl_mono c.1 (by omega) hx))⟩, hsub⟩
  obtain ⟨hgl, hsubl⟩ := hgood _ (RWalk.last_mem _)
  obtain ⟨hgf, hsubf⟩ := hgood _ (RWalk.first_mem _)
  have hrl : (ω ι.1).last.2 ≤ RW := ((ω ι.1).mem _ (RWalk.last_mem _)).2
  -- the restriction to the last cube
  have hsr : secondRest (enl (ω' (e (a ι)).1).last.1 ((ω' (e (a ι)).1).last.2 + 4)) Φ' =
      G.τ.transportSrc G.X (secondRest (enl (ω ι.1).last.1 ((ω ι.1).last.2 + 4)) Φ) := by
    rw [walkImage_last hW]
    refine G.secondRest_transport hgl (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))) hsm)
      hXι (fun x hx => hsubl (enl_mono _ (by omega) hx)) hE
  -- `CubeOK` at the first cube
  have hωX : enl (ω ι.1).first.1 9 ⊆ (ω ι.1).X := fun x hx => hsubf (enl_mono _ (by omega) hx)
  have hok : G.CubeOK Φ.U Φ'.U (ω ι.1).first.1 := by
    refine G.cubeOK_of_region Φ.U Φ'.U _ hgf.1 hgf.2 (fun z hz μ hzμ => ?_)
      (hE.2.imp id fun hg z hz => hg z (hωX hz))
    have hz1 := hωX hz
    have hz2 := hωX hzμ
    have hzX := hXι hz1
    have hzX' := hXι hz2
    have h1 := hE.1.2.1 (G.τ.σ μ) (G.τ.map z) ⟨z, hz1, rfl⟩
      (by rw [← G.τ.map_add_unit G.N3 G.N3' μ hzX hzX']; exact ⟨_, hz2, rfl⟩)
    rw [h1.1, (G.τ.transportQuad_map Φ hz1 hzX).1 μ]
  -- the datum of the current
  have hw : K' (e (a ι)).1 Φ' (secondRest (enl (ω' (e (a ι)).1).last.1 ((ω' (e (a ι)).1).last.2 + 4)) Φ') =
      G.transportD (K ι.1 Φ (secondRest (enl (ω ι.1).last.1 ((ω ι.1).last.2 + 4)) Φ)) := by
    rw [hsr]
    exact hK Φ Φ' hΦ hE _
  exact (congrArg (fun x => WalkFamilies.jop G.S' G.n (Vq (hS G.S') G.S'.mT G.S'.k Φ'.U G.n) x (G.transportD f))
    hw).trans (G.jop_tr hL5 hok hbO _ (fun c hc => by
      by_contra h
      exact hc (hsupp ι.1 Φ _ c h)) f)

end WGrid

end GridMaps
end CoreLean
