module

public import CoreLean.LAPermDirect1
public import CoreLean.LAPermField
public import CoreLean.LAIIFC10
public import CoreLean.LADirectAgree

@[expose] public section

/-! # The functions of the constituents of the first kind agree at a real pair

BALABAN_CORE.tex, `lem:permuted-grid-maps`. For a constituent `𝔠 = (τ, □)`, `τ = (j, X, z)`, with `Ĉ_𝔠 ⊂ Y`, a real representative of the
space of `Z ⊃ Y`, and a `𝔤^c`-valued field `𝓗` with the bounds of `cor:direct-terms`(i) on `X`, the function `𝖪_𝔠` at `𝓗` equals that of the
image of `𝔠` at a corresponding field, when the old terms correspond at the real pairs (`DirectFnsAgree`, `directFnsAgree_perm`). The field
bounds on `X` pass to the image (`fieldBounds_map`) and hold with `3η` along the line through the hermitian parts
(`FieldBounds.real_line`), so the moved pairs of both sides lie in the spaces of the terms (`kMoved_of_bounds`) and both functions are
holomorphic there (`KDirectP_analyticAt`); then `KDirect_grid_line` applies.
* `FieldBounds.real_line`, `fieldBounds_map`, `directFnsAgree_perm`. -/

open Set Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices WalkFamilies SequenceAverages SequenceIndex LatticePaths StepCubes RetainedUnit PairConcrete RetainedVariational

/-- **The bounds along the line through the hermitian parts**: three times those of `𝓗`, for `|z| ≤ 2`. -/
theorem FieldBounds.real_line {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier) {β η : ℝ} {H : Form1 N (SequenceAverages.N0 S)}
    (hF : FieldBounds S X j U β η H) {z : ℂ} (hz : ‖z‖ ≤ 2) : FieldBounds S X j U β (3 * η) (fieldLine H z) := by
  have hη : 0 ≤ η := hF.nonneg
  have hc := hF.conjTranspose hU
  have h1 : FieldBounds S X j U β (1 / 2 * (η + η)) (fun μ x => (1 / 2 : ℂ) • (H μ x + (H μ x)ᴴ)) :=
    (hF.add hc).smul (s := (1 / 2 : ℂ)) (by norm_num)
  have h2 : FieldBounds S X j U β (1 / 2 * (η + 1 * η)) (fun μ x => (-Complex.I / 2) • (H μ x - (H μ x)ᴴ)) := by
    have h := (hF.add (hc.smul (s := (-1 : ℂ)) (ρ := 1) (by simp))).smul (s := -Complex.I / 2) (ρ := 1 / 2) (by simp)
    have e : (fun μ x => (-Complex.I / 2) • (H μ x - (H μ x)ᴴ)) = (-Complex.I / 2) • (H + (-1 : ℂ) • fun μ x => (H μ x)ᴴ) :=
      funext fun μ => funext fun x => by
        show _ = (-Complex.I / 2) • (H μ x + (-1 : ℂ) • (H μ x)ᴴ)
        rw [neg_one_smul, sub_eq_add_neg]
    rw [e]; exact h
  exact (h1.add (h2.smul hz)).mono_h (by linarith only [hη])

/-- The line through the hermitian parts of a `𝔤^c`-valued form is `𝔤^c`-valued. -/
theorem fieldLine_lieC {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} {H : Form1 N n} (hH : ∀ μ x, H μ x ∈ G.lieC)
    (z : ℂ) (μ : Fin 4) (x : Site n) : fieldLine H z μ x ∈ G.lieC := by
  obtain ⟨p1, p2, -⟩ := GaugeGroup.lieC_parts hG (hH μ x)
  exact (G.lieCSubmodule hG).add_mem (G.lie_subset_lieC p1) ((G.lieCSubmodule hG).smul_mem z (G.lie_subset_lieC p2))

end RetainedSmallField

namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit PairConcrete RetainedVariational

variable {G : WGrid} {N : ℕ} [NeZero N]

/-- **The field bounds on a union of cubes pass to the image under the grid map.** -/
theorem fieldBounds_map {X : Set (Tor (ellT G.S.L G.S.mT))} {X' : Set (Tor (ellT G.S'.L G.S'.mT))} (hWX : fineSet G.T X ⊆ G.X)
    (hWW : G.τ.map '' fineSet G.T X = fineSet G.T' X') (hdeep : ∀ x ∈ fineSet G.T X, ∀ μ, x + CoreLean.unit _ μ ∈ G.X) {m j : ℕ}
    (hU1 : IsCubeUnion G.T (piSide (S := G.T) m j) X) (hU1' : IsCubeUnion G.T' (piSide (S := G.T') m j) X')
    (hN7 : 7 ≤ SequenceAverages.N0 G.T) (hN7' : 7 ≤ SequenceAverages.N0 G.T')
    (hNj : 4 * (G.T.L ^ j + 2) < SequenceAverages.N0 G.T) (hNj' : 4 * (G.T.L ^ j + 2) < SequenceAverages.N0 G.T')
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (hU : ∀ μ x, x ∈ fineSet G.T X → U' (G.τ.σ μ) (G.τ.map x) = U μ x)
    {H : Form1 N (SequenceAverages.N0 G.T)} {H' : Form1 N (SequenceAverages.N0 G.T')}
    (hH : ∀ ν x, x ∈ G.X → H' (G.τ.σ ν) (G.τ.map x) = H ν x) {β h : ℝ} (hF : FieldBounds G.S X j U β h H) :
    FieldBounds G.S' X' j U' β h H' := by
  have hsp : sp G.S'.L G.S'.k j = sp G.S.L G.S.k j := by rw [G.hL, G.hk]
  refine ⟨?_, ?_, ?_⟩
  · have e : sup1On G.S' X' H' = sup1On G.S X H := sup1On_map G.τ hN7 hN7' hWX hWW fun μ y hy => hH μ y (hWX hy.1)
    rw [hsp, e]; exact hF.sup
  · have e : supGradOn G.S' X' U' H' = supGradOn G.S X U H :=
      supGradOn_map G.τ hN7 hN7' hWX hWW G.a0_eq (fun μ y hy => hU μ y hy.1) fun ν y hy => hH ν y (hWX hy)
    rw [hsp, e]; exact hF.grad
  · obtain ⟨C, hC, hCe⟩ := hU1
    obtain ⟨C', hC', hCe'⟩ := hU1'
    have hodd := piSide_odd (S := G.T) m j
    have hodd' := piSide_odd (S := G.T') m j
    have eL : 2 * (G.T'.L ^ (m + j) / 2) + 1 = 2 * (G.T.L ^ (m + j) / 2) + 1 := by
      rw [show G.T'.L = G.S.L from G.hL]
      rfl
    rw [eL] at hodd'
    rw [hodd] at hC hCe
    rw [hodd'] at hC' hCe'
    have hg : ∀ (q : Fin 4 × Fin 4) x, x ∈ fineSet G.T X →
        Transports.gradU (aC G.S') U' H' (Equiv.prodCongr G.τ.σ G.τ.σ q) (G.τ.map x) = Transports.gradU (aC G.S) U H q x := fun q x hx => by
      show (aC G.S')⁻¹ • (Ad (U' (G.τ.σ q.1) (G.τ.map x)) (H' (G.τ.σ q.2) (G.τ.map x + CoreLean.unit _ (G.τ.σ q.1))) -
        H' (G.τ.σ q.2) (G.τ.map x)) = (aC G.S)⁻¹ • (Ad (U q.1 x) (H q.2 (x + CoreLean.unit _ q.1)) - H q.2 x)
      rw [← G.map_add_unit (hWX hx) (hdeep x hx q.1), hU q.1 x hx, hH q.2 x (hWX hx), hH q.2 _ (hdeep x hx q.1),
        show aC G.S' = aC G.S from G.aC_eq]
    have e : holderGradOn G.S' X' j U' β H' = holderGradOn G.S X j U β H := by
      unfold holderGradOn
      have ht : ∀ {S : SeqDom} {Y : Set (Tor (ellT S.L S.mT))},
          (fun (q : Fin 4 × Fin 4) (x x' : Site (SequenceAverages.N0 S)) =>
            pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ Y) =
          fun q x x' => True ∧ pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ Y := fun {S Y} => by
        funext q x x'; simp
      rw [ht, ht]
      rw [hCe] at hWX hWW hg hU ⊢
      rw [hCe'] at hWW ⊢
      exact holderOn_map G.τ (le_trans (by norm_num) hN7) (le_trans (by norm_num) hN7') G.hL hC hC' hWX hWW
        (fun q : Fin 4 × Fin 4 => squareOffsets q.1 q.2)
        (fun q => squareOffsets_nonempty q.1 q.2) (fun q => by simp [squareOffsets])
        (fun q => CoreLean.RetainedSmallField.squareOffsets_range q.1 q.2) (fun _ => True)
        (Equiv.prodCongr G.τ.σ G.τ.σ) (fun _ => Iff.rfl)
        (fun q ν => offsets_perm G.τ.σ (squareOffsets_perm G.τ.σ q.1 q.2) _ _ ν) j hNj hNj' (fun μ y hy _ => hU μ y hy) β _ _ hg
    rw [hsp, e]; exact hF.holder

open scoped Classical in
/-- **The functions of corresponding constituents of the first kind agree at a real pair** (see the module documentation). -/
theorem directFnsAgree_perm {GG : GaugeGroup N} (hG : GG.LieInput) (hGc : IsClosed GG.mats)
    (hconn : IsConnected (GG.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a cd : ℝ, 0 < a ∧ 0 < cd ∧ ∀ (G : WGrid) (hmM : G.S'.mM = G.S.mM)
      (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
      (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
      (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
      (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
      (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
      (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
      (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
        3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
      {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n)
      (hNt : OD'.Nt = OD.Nt) (T : Finset (OldTerm G.S)) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
      (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S') (hSL : G.S.L = R₀.L) (hSL' : G.S'.L = R₀.L)
      (hSame : Q.P.SameNumbers P₀) (hSame' : Q'.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hϱ' : Q'.P.ϱ ≤ Q'.layer.ϱb)
      (hMQ : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM)
      (hMQ' : 2 * (27 + G.S'.L) * G.S'.L ^ Q'.mc ≤ G.S'.L ^ G.S'.mM) (hβd0 : 0 ≤ Q.βd) (hβQ : Q'.βd = Q.βd)
      (hRS : 27 ≤ G.S.R) (hRS' : 27 ≤ G.S'.R) (hΩ2 : G.S.Ω (G.n + 2) = ∅) (hΩ2' : G.S'.Ω (G.n + 2) = ∅)
      (hML2 : G.S.L ^ 2 ≤ G.S.L ^ G.S.mM) (hML2' : G.S'.L ^ 2 ≤ G.S'.L ^ G.S'.mM)
      (hN4 : 4 * (G.T.L ^ G.n + 2) < SequenceAverages.N0 G.T) (hN4' : 4 * (G.T'.L ^ G.n + 2) < SequenceAverages.N0 G.T')
      {αr₀ αr₁ E₀ κr : ℝ} (hαr₀ : 0 < αr₀) (hαr₁ : 0 < αr₁) (hαr₀a : αr₀ ≤ a) (hαr₁a : αr₁ ≤ a)
      (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
      (TR : ∀ j : ℕ, OldFamily (S := G.S) Q j αr₀ αr₁ E₀ κr) (hET : ∀ j, E j = (TR j).E)
      (TR' : ∀ j : ℕ, OldFamily (S := G.S') Q' j αr₀ αr₁ E₀ κr) (hET' : ∀ j, E' j = (TR' j).E)
      (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
        (OldTerm.triple j X z : OldTerm G.S).Mem OD →
        (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
        ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
          (p : PairOn (N := N) G.T X), p ∈ (TR j).dom.set X → (∀ b, p.1 b ∈ GG.carrier) → (∀ b, p.2 b ∈ GG.lie) →
        E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
      {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZZ : fineSet G.T Z ⊆ G.X)
      (hZZ' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z') (q : PairOn (N := N) G.T Z) (hq₁ : ∀ b, q.1 b ∈ GG.carrier)
      (hq₂ : ∀ b, q.2 b ∈ GG.lie)
      (hZq : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) (G.n + 1)) Z) (hYZ : centreYc G.S G.n G.mw G.hmw G.hC Y ⊆ Z)
      (hZq' : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (G.n + 1)) Z')
      (hYZ' : centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) ⊆ Z')
      {α₀' α₁' : ℝ} (hα₀'0 : 0 ≤ α₀') (hα₁'0 : 0 ≤ α₁') (h6 : 6 * α₀' ≤ G.S.L * αr₀) (h2 : 2 * α₁' ≤ G.S.L * αr₁)
      (Ux : SupportedConfig G.S (fineSet G.S Z) N) (A' : XBonds G.S Z → Matrix (Fin N) (Fin N) ℂ)
      (hrep : PairSpaceRep Q (G.n + 1) Z α₀' α₁' α₀' q Ux A')
      (harg : ∀ j X z, (OldTerm.triple j X z).Mem OD → hatCells G.S G.n G.mw G.hmw G.hC hmn X ⊆ Y →
        (restrictPairTo G.S Z X q, restrictRealTo G.S Z X Ux) ∈ (TR j).dom.arg X)
      (Ux' : SupportedConfig G.S' (fineSet G.S' Z') N) (A'' : XBonds G.S' Z' → Matrix (Fin N) (Fin N) ℂ)
      (hrep' : PairSpaceRep Q' (G.n + 1) Z' α₀' α₁' α₀' (pairPush hZZ hZZ' q) Ux' A'')
      (harg' : ∀ j X z, (OldTerm.triple j X z).Mem OD' → hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' X ⊆ Y.image G.cellMap →
        (restrictPairTo G.S' Z' X (pairPush hZZ hZZ' q), restrictRealTo G.S' Z' X Ux') ∈ (TR' j).dom.arg X)
      (U : Config N (SequenceAverages.N0 G.T)) (U' : Config N (SequenceAverages.N0 G.T'))
      (hUG : ∀ μ x, U μ x ∈ GG.carrier) (hUG' : ∀ μ x, U' μ x ∈ GG.carrier)
      (hUZ : ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet G.S Z) μ → U μ x = supportedConfigValue G.S (fineSet G.S Z) Ux μ x)
      (hUZ' : ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet G.S' Z') μ →
        U' μ x = supportedConfigValue G.S' (fineSet G.S' Z') Ux' μ x)
      (hUU : ∀ μ, ∀ x ∈ G.X, U' (G.τ.σ μ) (G.τ.map x) = U μ x)
      {η : ℝ} (hη : 3 * η < cd * min αr₀ αr₁),
      G.DirectFnsAgree hG hmM hvd hdN hdN' hmn hMs hMs' hsm hsm' Y OD T E E' hZZ hZZ' q U Q.βd η := by
  obtain ⟨a₁, c₁, ha₁, hc₁, hDT, -⟩ := cor_direct_terms GG hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₂, c₂, ha₂, hc₂, hKM⟩ := kMoved_of_bounds GG hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cζ, hcζ, hTG⟩ := term_geometry_v
  have hComplex := AverageHolo.carrier_le_complexified GG hGc hconn
  refine ⟨min a₁ a₂, min c₁ c₂ / 3, lt_min ha₁ ha₂, by positivity, ?_⟩
  intro G hmM hvd hdN hdN' hmn hab' hmn' hMs hMs' hsm hsm' h3s Y hR OD OD' hNt T hT Q Q' hSL hSL' hSame hSame' hϱ hϱ' hMQ hMQ'
    hβd0 hβQ hRS hRS' hΩ2 hΩ2' hML2 hML2' hN4 hN4' αr₀ αr₁ E₀ κr hαr₀ hαr₁ hαr₀a hαr₁a E E' TR hET TR' hET' hE Z Z' hZZ hZZ' q
    hq₁ hq₂ hZq hYZ hZq' hYZ' α₀' α₁' hα₀'0 hα₁'0 h6 h2 Ux A' hrep harg Ux' A'' hrep' harg' U U' hUG hUG' hUZ hUZ' hUU η hη j X z i hk H H'
    hHl hFB hHH
  have hm0 : 0 < min αr₀ αr₁ := lt_min hαr₀ hαr₁
  -- the term and its image
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hP4 : (4 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by exact_mod_cast four_le_P (G := G)
  obtain ⟨⟨hk12, -⟩, hcc⟩ := Finset.mem_filter.1 hk |>.imp_left Finset.mem_filter.1
  obtain ⟨hτT, -⟩ := (mem_consK12 OD T _ i).1 hk12
  have hτ := (hT _).1 hτT
  have hcc0 : hatCells G.S G.n G.mw G.hmw G.hC hmn X ⊆ Y := hcc
  obtain ⟨hτ', -, hfine, hdeep⟩ := triple_facts hmM hvd hdN hdN' hsm hsm' hmn hab' hR.lat hR.deep hR.marg hR.marg'
    hR.half hR.half' OD OD' hNt hτ hcc0
  obtain ⟨hi, -, -⟩ := f12_good hmM hvd hdN hdN' hmn hab' hsm hsm' hR OD OD' hNt T hT hk
  have hXX : fineSet G.T X ⊆ G.X := fun x hx => by
    have := hdeep x hx 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  have hcc' : hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' (G.domMap j X) = (hatCells G.S G.n G.mw G.hmw G.hC hmn X).image G.cellMap :=
    hatCells_map hmM hvd hdN hdN' (by linarith only [hsm, hP0]) (by linarith only [hsm', hP0]) hmn hmn' hfine
      fun x hx w hw => hdeep x hx w fun ν => (hw ν).trans (by linarith only [hP0])
  have hcY' : hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' (G.domMap j X) ⊆ Y.image G.cellMap := by
    rw [hcc']; exact Finset.image_subset_image hcc0
  have hargX := harg j X z hτ hcc0
  have hargX' := harg' _ _ _ hτ' hcY'
  obtain ⟨hj1, hjn, hzZ, hXl, hzX, hXΛ⟩ := hτ
  obtain ⟨-, -, hzZ', hXl', hzX', hXΛ'⟩ := hτ'
  -- `X ⊂ X̂ ⊂ Y ⊂ Z` and the image
  have hXc : IsCubeUnion G.T (piSide (S := G.T) G.S.mM j) X := by
    have h0 := hXl.isCubeUnion
    rw [GridMaps.gridSide_eq_piSide] at h0
    exact h0
  have hXc0 : IsCubeUnion G.T' (piSide (S := G.T') G.S'.mM j) (G.domMap j X) := by
    have h0 := hXl'.isCubeUnion
    rw [GridMaps.gridSide_eq_piSide] at h0
    exact h0
  have hXZ : X ⊆ Z := fun y hy => by
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (cubeUnion_sub_centre_hat_le G.S G.n G.mw G.hmw G.hC hmn hjn hXc hy)
    exact hYZ (mem_iUnion₂.2 ⟨c, hcc0 hc, hyc⟩)
  have hXZ' : G.domMap j X ⊆ Z' := fun y hy => by
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (cubeUnion_sub_centre_hat_le G.S' G.n G.mw G.hmw' G.hC' hmn' hjn hXc0 hy)
    exact hYZ' (mem_iUnion₂.2 ⟨c, hcY' hc, hyc⟩)
  -- the restrictions are representatives of the spaces of the terms
  have hq := direct_terms_iii_rep (Q := Q) hjn G.hn hXZ hZq hα₀'0 hα₁'0 h6 h2 hrep
  have hLL : (G.S'.L : ℝ) = G.S.L := by rw [show G.S'.L = G.S.L from G.hL]
  have hq' := direct_terms_iii_rep (Q := Q') hjn G.hn' hXZ' hZq' hα₀'0 hα₁'0 (h6.trans_eq (by rw [hLL])) (h2.trans_eq (by rw [hLL])) hrep'
  have hpush := restrictPairTo_push hZZ hZZ' hXX hfine q
  have hq'' := (congrArg (fun p => PairSpaceRep Q' j (G.domMap j X) (αr₀ / 2) (αr₁ / 2) (αr₀ / 2) p
    (restrictRealTo G.S' Z' (G.domMap j X) Ux') (restrictFormTo G.S' Z' (G.domMap j X) A'')) hpush).mp hq'
  have hargX'' := (congrArg (fun p => (p, restrictRealTo G.S' Z' (G.domMap j X) Ux') ∈ (TR' j).dom.arg (G.domMap j X)) hpush).mp hargX'
  have hUX : ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet G.S X) μ →
      U μ x = supportedConfigValue G.S (fineSet G.S X) (restrictRealTo G.S Z X Ux) μ x := fun μ x hx => by
    rw [hUZ μ x ⟨hXZ hx.1, hXZ hx.2⟩]
    exact (support_config_value_on G.S (fineSet G.S X) (supportedConfigValue G.S (fineSet G.S Z) Ux) μ x hx).symm
  have hUX' : ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet G.S' (G.domMap j X)) μ →
      U' μ x = supportedConfigValue G.S' (fineSet G.S' (G.domMap j X)) (restrictRealTo G.S' Z' (G.domMap j X) Ux') μ x :=
    fun μ x hx => by
      rw [hUZ' μ x ⟨hXZ' hx.1, hXZ' hx.2⟩]
      exact (support_config_value_on G.S' (fineSet G.S' (G.domMap j X)) (supportedConfigValue G.S' (fineSet G.S' Z') Ux') μ x hx).symm
  -- the restricted pair is real
  have hqX₁ : ∀ b, (restrictPairTo G.T Z X q).1 b ∈ GG.carrier := fun b => by
    show supportedConfigValue G.T (fineSet G.T Z) q.1 b.val.1 b.val.2 ∈ GG.carrier
    unfold supportedConfigValue
    split_ifs
    · exact hq₁ _
    · exact GG.carrier.one_mem
  have hqX₂ : ∀ b, (restrictPairTo G.T Z X q).2 b ∈ GG.lie := fun b => by
    show formValue G.T Z q.2 b.val.1 b.val.2 ∈ GG.lie
    unfold formValue
    split_ifs
    · exact hq₂ _
    · exact GG.zero_mem_lie
  -- the sizes of the lattices
  have hpj : G.S.L ^ j ≤ G.S.L ^ G.n := Nat.pow_le_pow_right G.S.Lpos hjn
  have hpj' : G.S'.L ^ j ≤ G.S'.L ^ G.n := Nat.pow_le_pow_right G.S'.Lpos hjn
  have hN4S : 4 * (G.S.L ^ G.n + 2) < SequenceAverages.N0 G.S := hN4
  have hN4S' : 4 * (G.S'.L ^ G.n + 2) < SequenceAverages.N0 G.S' := hN4'
  have hN4j : 4 * (G.S.L ^ j + 2) < SequenceAverages.N0 G.S := by omega
  have hN4j' : 4 * (G.S'.L ^ j + 2) < SequenceAverages.N0 G.S' := by omega
  have hN2j : 2 * (G.S.L ^ j + 2) < SequenceAverages.N0 G.S := by omega
  have hN2j' : 2 * (G.S'.L ^ j + 2) < SequenceAverages.N0 G.S' := by omega
  -- the functions `ζ` of the cubes
  have hζ : ZetaBounds G.S X j cζ (zetaSite i) := by
    by_cases h0 : ∃ x, G.S.ef x ∈ OD.Λ j ∧ seqZeta G.S G.n i (G.S.ef x) ≠ 0
    · exact (hTG G.S G.n G.hn hRS hΩ2 hML2 OD (.triple j X z) ((hT _).1 hτT) i h0).2 X
    · push Not at h0
      exact ZetaBounds.of_vanish hcζ.le fun x hx => h0 x (hXΛ hx)
  have hζ' : ZetaBounds G.S' (G.domMap j X) j cζ (zetaSite (gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i)) := by
    by_cases h0 : ∃ x, G.S'.ef x ∈ OD'.Λ j ∧ seqZeta G.S' G.n (gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i) (G.S'.ef x) ≠ 0
    · exact (hTG G.S' G.n G.hn' hRS' hΩ2' hML2' OD' (.triple j (G.domMap j X) (G.cellMap z)) ⟨hj1, hjn, hzZ', hXl', hzX', hXΛ'⟩ _ h0).2 _
    · push Not at h0
      exact ZetaBounds.of_vanish hcζ.le fun x hx => h0 x (hXΛ' hx)
  -- the fields and their bounds along the line
  have hHp : formProj hG H = H := formProj_of_mem hG hHl
  have hH1l : ∀ μ x, formProj hG H' μ x ∈ GG.lieC := fun μ x => formProj_mem hG H' μ x
  have hH1 : ∀ ν x, x ∈ G.X → formProj hG H' (G.τ.σ ν) (G.τ.map x) = H ν x := fun ν x hx => by
    rw [formProj_apply, hHH x hx ν, ← formProj_apply, hHp]
  have hF : ∀ w : ℂ, ‖w‖ < 2 → FieldBounds G.S X j U Q.βd (3 * η) (fieldLine H w) := fun w hw => FieldBounds.real_line (S := G.S) hUG hFB hw.le
  have hN7 : 7 ≤ SequenceAverages.N0 G.S := by omega
  have hN7' : 7 ≤ SequenceAverages.N0 G.S' := by omega
  have hdeep1 : ∀ x ∈ fineSet G.T X, ∀ μ, x + CoreLean.unit _ μ ∈ G.X := fun x hx μ => by
    rw [GridMaps.add_unit_eq_ofs]
    refine hdeep x hx _ fun ν => ?_
    by_cases h : ν = μ
    · subst h; rw [Pi.single_eq_same, abs_one]; linarith only [hP4]
    · rw [Pi.single_eq_of_ne h, abs_zero]; positivity
  have hF' : ∀ w : ℂ, ‖w‖ < 2 → FieldBounds G.S' (G.domMap j X) j U' Q'.βd (3 * η) (fieldLine (formProj hG H') w) := fun w hw => by
    rw [hβQ]
    rw [hmM] at hXc0
    exact fieldBounds_map hXX hfine hdeep1 hXc hXc0 hN7 hN7' hN4j (by rw [show G.T.L = G.T'.L from G.hL.symm]; exact hN4j')
      (fun μ x hx => hUU μ x (hXX hx)) (fun ν x hx => fieldLine_congr (hH1 ν x hx) w) (hF w hw)
  have hη0 : 0 ≤ 3 * η := (hF 0 (by simp)).nonneg
  -- the constants
  have hh : 0 < min c₁ c₂ / 3 * min αr₀ αr₁ := by positivity
  have hh1 : min c₁ c₂ / 3 * min αr₀ αr₁ ≤ c₁ * min αr₀ αr₁ / 3 := by
    have := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hm0.le; linarith only [this]
  have hh2 : min c₁ c₂ / 3 * min αr₀ αr₁ ≤ c₂ * min αr₀ αr₁ / 3 := by
    have := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hm0.le; linarith only [this]
  have hz1 : z ∈ G.S.TL j ∩ X := ⟨(OD.Zs_sub j hzZ).1, hzX⟩
  have hz1' : G.cellMap z ∈ G.S'.TL j ∩ G.domMap j X := ⟨(OD'.Zs_sub j hzZ').1, hzX'⟩
  have hnk := G.hn
  have hnk' := G.hn'
  refine (congrArg (fun p => KDirect (S := G.S') (n := G.n) hG (E' j) (G.cellMap z) (gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i)
    p (formProj hG H')) hpush).trans (Eq.trans ?_ (congrArg (fun K => KDirect (S := G.S) (n := G.n) hG (E j) z i
      (restrictPairTo G.T Z X q) K) hHp).symm)
  rw [hET j, hET' j]
  exact KDirect_grid_line hXX hfine hG hComplex (TR j) (TR' j) hXl hXl' hz1 hz1'
    (fun p h1 h2 hp _ => by
      rw [← hET j, ← hET' j]
      exact hE j X z ((hT _).1 hτT) (fun x hx => by
        obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (cubeUnion_sub_centre_hat_le G.S G.n G.mw G.hmw G.hC hmn hjn hXc hx)
        exact mem_iUnion₂.2 ⟨c, hcc0 hc, hyc⟩) hXX hfine p hp h1 h2) i _
    (restrictPairTo G.T Z X q) hqX₁ hqX₂ H (formProj hG H') hHl hH1l (fun μ y hy => hH1 μ y (hXX hy.1))
    (fun x hx w hw => hdeep x hx w fun ν => (hw ν).trans (by linarith only [hP4]))
    (fun x hx w hw => gidxMap_zeta hmM hvd hdN hdN' hmn hab' hMs hMs' hsm hsm' h3s (fun w' hw' => by
      rw [GridMaps.ofs_ofs]
      refine hdeep x hx _ fun ν => ?_
      rw [Pi.add_apply]
      have t := abs_add_le (w ν) (w' ν)
      linarith only [t, hw ν, hw' ν, hP4]) i hi)
    (fun w hw => (congrArg (KMoved hG (TR j).dom i (restrictPairTo G.T Z X q))
      (formProj_of_mem hG (fieldLine_lieC hG hHl w))).mp
      (hKM G.S G.n Q hSL hSame hϱ hMQ (by omega) hαr₀.le hαr₁.le (hαr₀a.trans (min_le_right _ _)) (hαr₁a.trans (min_le_right _ _))
        (TR j) hXl hz1 hh hcζ.le hh2 i hζ ⟨hq, hargX⟩ hN2j hN4j hUX hη.le (fieldLine_lieC hG hHl w) (hF w hw)))
    (fun w hw => (congrArg (KMoved hG (TR' j).dom (gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i) (pairPush hXX hfine (restrictPairTo G.T Z X q)))
      (formProj_of_mem hG (fieldLine_lieC hG hH1l w))).mp
      (hKM G.S' G.n Q' hSL' hSame' hϱ' hMQ' (by omega) hαr₀.le hαr₁.le (hαr₀a.trans (min_le_right _ _)) (hαr₁a.trans (min_le_right _ _))
        (TR' j) hXl' hz1' hh hcζ.le hh2 _ hζ' ⟨hq'', hargX''⟩ hN2j' hN4j' hUX' hη.le (fieldLine_lieC hG hH1l w) (hF' w hw)))
    (fun w hw => (KDirectP_analyticAt hDT Q hSL hSame hϱ hMQ (by omega) hαr₀.le hαr₁.le (hαr₀a.trans (min_le_left _ _))
      (hαr₁a.trans (min_le_left _ _)) (TR j) hXl hz1 hh hcζ.le hh1 i hζ ⟨hq, hargX⟩ hN2j hN4j hβd0 hUG hUX hη0 hη
      (fieldLine_lieC hG hHl w) (hF w hw)).differentiableAt)
    (fun w hw => (KDirectP_analyticAt hDT Q' hSL' hSame' hϱ' hMQ' (by omega) hαr₀.le hαr₁.le (hαr₀a.trans (min_le_left _ _))
      (hαr₁a.trans (min_le_left _ _)) (TR' j) hXl' hz1' hh hcζ.le hh1 _ hζ' ⟨hq'', hargX''⟩ hN2j' hN4j' (hβd0.trans_eq hβQ.symm) hUG' hUX' hη0 hη
      (fieldLine_lieC hG hH1l w) (hF' w hw)).differentiableAt)

end WGrid
end GridMaps
end CoreLean
