module

public import CoreLean.MW2a
public import CoreLean.MW2f1
public import CoreLean.GridBIW3
public import CoreLean.GridC2c

@[expose] public section

/-! # The family `Δ^{(2)}` of `lem:minimiser-walks`(iv) under grid maps

The term of `Δ^{(2)}` of an index `κ` of `(𝒯_κ)` is `Δ^{(2)}_w` with `w = 𝒯_κ` applied to the second entries of the
quadruple restricted to `□̃_m^{r_m+4}` of the last cube (`deltaTerm`), on the doubled walk, whose support is that of
the walk (`RWalk.double_X`) and whose image is the doubled image (`walkImage_double`). The restriction of a quadruple
related to the transport of another is the transport of the restriction (`secondRest_transport`); the data `w` vanish
off the bonds with their initial site in `□̃_0⁰` of the first cube, which lie within `2L^{m_w+n}` of its centre
(`near_of_enl0`); and the first cube has `CubeOK`. So the family is transported with `(𝒯_κ)`, by `delta2w_transport`
(`famTransport_delta`).
* `RWalk.double_X`, `walkImage_double`, `WGrid.near_of_enl0`, `WGrid.secondRest_transport`,
  `WGrid.famTransport_delta`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages

variable {N : ℕ}

section Double

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The doubled walk of the image is the image of the doubled walk.** -/
lemma walkImage_double {T' : SeqDom} {hM' : 12 ≤ T'.L ^ T'.mM} {hR' : 12 * T'.L ≤ T'.R}
    {ΩD' : Set (Tor (ellT T'.L T'.mT))} {hD' : GridDirichlet T' hM' hR' ΩD'} {n : ℕ}
    {X : Set (Site (SequenceAverages.N0 S))} {τ : GridMap S T' n X} {hk : T'.k = S.k} {ω : RWalk hD RW}
    {ω' : RWalk hD' RW} (h : WalkImage τ hk ω ω') : WalkImage τ hk ω.double ω'.double := by
  show doubledCubes ω'.cubes = (doubledCubes ω.cubes).map _
  have e : ω'.cubes = ω.cubes.map fun c => (τ.cubeMap (hM' := hM') (hR' := hR') hk c.1, c.2) := h
  rw [e]
  unfold doubledCubes
  rw [List.map_append, List.map_reverse, List.map_dropLast]

end Double

namespace WGrid

variable (G : WGrid)

/-- **The sites of `□̃⁰` of a good cube lie within `2L^{m_w+n}` of its centre.** -/
lemma near_of_enl0 {q : Cube G.T G.hM G.hR} (hg : G.Good q) {z : Site (SequenceAverages.N0 G.T)}
    (hz : z ∈ enl q 0) : ∀ ν, |(z ν - ciSite q ν).valMinAbs| ≤ 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
  intro ν
  have hP : ((G.T.L ^ (G.T.mM + (q.1 : ℕ)) : ℕ) : ℤ) = ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := rfl
  rw [mem_enl_iff_vma] at hz
  obtain ⟨h1, h2⟩ := hz ν
  rw [hP] at h1 h2
  simp only [zero_add, Nat.cast_one, one_mul] at h1 h2
  have hL0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
  rw [abs_le]
  constructor <;> omega

/-- **The restriction of a quadruple related to the transport of another is the transport of the restriction**:
for `□̃^{a+2}` of a good cube inside a region `Y ⊆ X`, `2(a + 1)L^{m_w+n} ≤ N₀`. -/
lemma secondRest_transport {c : Cube G.T G.hM G.hR} (hc : G.Good c) {a : ℕ}
    (hsm : 2 * (a + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T) {Y : Set (Site (SequenceAverages.N0 G.T))}
    (hY : Y ⊆ G.X) (hsub : enl c (a + 2) ⊆ Y) {Φ : Quad G.T N} {Φ' : Quad G.T' N}
    (hE : G.τ.QuadCorr Y Φ Φ') :
    secondRest (enl (G.cm c) a) Φ' = G.τ.transportSrc G.X (secondRest (enl c a) Φ) := by
  classical
  have hlev := G.good_level hc
  have href := hc.2 (refSite_mem_enl c 9)
  have hci := hc.2 (ciSite_mem_enl c 9)
  have hEX : enl c a ⊆ G.X := fun x hx => hY (hsub (enl_mono c (by omega) hx))
  have hiff := fun {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) =>
    G.τ.mem_enl_map (hM' := G.hM') (hR' := G.hR') G.hk G.hL rfl c (by omega) href hci a hx
  -- a restricted function and its transport
  have key : ∀ (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)
      (f' : Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ),
      (∀ x ∈ enl c a, f' (G.τ.map x) = f x) →
      (fun y' => if y' ∈ enl (G.cm c) a then f' y' else 0) =
        G.τ.transportL G.X (fun x => if x ∈ enl c a then f x else 0) := by
    intro f f' hf
    funext y'
    by_cases hy : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y'
    · obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hy
      rw [G.τ.transportL_map_mem _ hx hx]
      by_cases hxE : x ∈ enl c a
      · rw [if_pos ((hiff hx).1 hxE), if_pos hxE, hf x hxE]
      · rw [if_neg (fun h => hxE ((hiff hx).2 h)), if_neg hxE]
    · rw [G.τ.transportL_nmem _ hy]
      have hy' : y' ∉ enl (G.cm c) a := fun h => by
        obtain ⟨x, hx, rfl⟩ := G.enl_img_big hc hsm hEX h
        exact hy ⟨x, ⟨hx, hx⟩, rfl⟩
      rw [if_neg hy']
  -- the neighbours of the sites of `□̃^a`
  have hY1 : ∀ x ∈ enl c a, ∀ μ, x + CoreLean.unit _ μ ∈ Y := fun x hx μ =>
    hsub (enl_mono c (by omega) (enl_add_unit hx μ))
  have hY2 : ∀ x ∈ enl c a, ∀ μ ν, x + CoreLean.unit _ μ + CoreLean.unit _ ν ∈ Y := fun x hx μ ν =>
    hsub (enl_add_unit (enl_add_unit hx μ) ν)
  have hYa : ∀ x ∈ enl c a, x ∈ Y := fun x hx => hsub (enl_mono c (by omega) hx)
  have hmap1 : ∀ x ∈ enl c a, ∀ μ, G.τ.map x + CoreLean.unit _ (G.τ.σ μ) ∈ G.τ.map '' Y := fun x hx μ => by
    rw [← G.τ.map_add_unit G.N3 G.N3' μ (hY (hYa x hx)) (hY (hY1 x hx μ))]
    exact ⟨_, hY1 x hx μ, rfl⟩
  have hmap2 : ∀ x ∈ enl c a, ∀ μ ν,
      G.τ.map x + CoreLean.unit _ (G.τ.σ μ) + CoreLean.unit _ (G.τ.σ ν) ∈ G.τ.map '' Y := fun x hx μ ν => by
    rw [← G.τ.map_add_unit G.N3 G.N3' μ (hY (hYa x hx)) (hY (hY1 x hx μ)),
      ← G.τ.map_add_unit G.N3 G.N3' ν (hY (hY1 x hx μ)) (hY (hY2 x hx μ ν))]
    exact ⟨_, hY2 x hx μ ν, rfl⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext μ' ν'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
    obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
    refine Eq.trans ?_ (G.transportSrc_fst _ μ ν).symm
    refine key _ _ fun x hx => ?_
    rw [hE.1.2.2 (G.τ.σ μ) (G.τ.σ ν) (G.τ.map x) ⟨x, hYa x hx, rfl⟩ (hmap1 x hx μ) (hmap1 x hx ν) (hmap2 x hx μ ν),
      (G.τ.transportQuad_map Φ (hYa x hx) (hY (hYa x hx))).2.1 μ ν]
  · refine key _ _ fun x hx => ?_
    rw [hE.1.1 (G.τ.map x) ⟨x, hYa x hx, rfl⟩, (G.τ.transportQuad_map Φ (hYa x hx) (hY (hYa x hx))).2.2.1]
  · funext μ'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
    refine Eq.trans ?_ (G.transportSrc_snd _ μ).symm
    refine key _ _ fun x hx => ?_
    rw [(hE.1.2.1 (G.τ.σ μ) (G.τ.map x) ⟨x, hYa x hx, rfl⟩ (hmap1 x hx μ)).2,
      (G.τ.transportQuad_map Φ (hYa x hx) (hY (hYa x hx))).2.2.2 μ]

variable [NeZero N]

/-- **`eq:walk-locality` for the family `Δ^{(2)}`** (`lem:minimiser-walks`(iv), `deltaTerm` on the doubled walks)
from the family `(𝒯_κ)`, whose data vanish off the bonds with their initial site in `□̃_0⁰` of the first cube, for
`2(R_W + 10)L^{m_w+n} ≤ N₀`. -/
theorem famTransport_delta {RW : ℕ} {I I' : Type*} {ω : I → RWalk G.hD RW} {ω' : I' → RWalk G.hD' RW}
    {K : I → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {K' : I' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hT : FamTransport G.τ G.hk (G.τ.transportSrc G.X) G.transportD 𝔔 (fun w => w.X) (fun w => w.X) ω K ω' K')
    (hsupp : ∀ ι Φ s (c : LBond G.T), WalkFamilies.cm c ∉ enl (ω ι).first.1 0 → K ι Φ s c = 0) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔 (fun w => w.X)
      (fun w => w.X) (fun ι => (ω ι).double) (fun ι Φ => deltaTerm (ω ι) (K ι) Φ) (fun ι => (ω' ι).double)
      (fun ι Φ => deltaTerm (ω' ι) (K' ι) Φ) := by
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
  show deltaTerm (ω' (e (a ι)).1) (K' (e (a ι)).1) Φ' (G.τ.transportF1 G.X f) =
    G.τ.transportF1 G.X (deltaTerm (ω ι.1) (K ι.1) Φ f)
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
  unfold deltaTerm
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap', hsr, hK Φ Φ' hΦ hE]
  exact G.delta2w_transport hok _ (fun c hc => G.near_of_enl0 hgf (by
    by_contra h
    exact hc (hsupp ι.1 Φ _ c h))) f

end WGrid

end GridMaps
end CoreLean
