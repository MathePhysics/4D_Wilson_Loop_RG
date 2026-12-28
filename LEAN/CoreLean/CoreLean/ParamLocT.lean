module

public import CoreLean.ParamFieldX
public import CoreLean.ParamLocQ
public import CoreLean.ParamLocR
public import CoreLean.ParamLocS

@[expose] public section

/-!
# `prop:parameter-field`(iv): the locality

`paramField_local`: for a set `C` splitting `Y(σ)` (a union of connected components of `Y(σ)`), two quadruples
admissible on `Y(σ)` which agree on `C`, parameters which agree on the cells meeting `C`, and data with equal rows in
`C`, the restrictions of `ℋ_n` to the bonds starting in `C` agree (the core's (iv): "the restriction of `ℋ_n(s; 𝔟)` to a
connected component of `Y(σ)` depends on `s`, on `𝔟`, and on the quadruple in that component only"), for data and
forces in the balls of the fixed points. The inputs: the operators with parameters are block-diagonal with equal
`C`-blocks (`pf_blocks`, `pf_blocksC`), the averages are twice differentiable at the rows (`remMap_contDiff_of_rem`), the
current is local (`pf_source_formP`), and `tripleSolCan_local_geom` with `locGeom_of_split`.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

/-- The remainder of the constraint at a row holomorphic at `0` makes the average twice differentiable there. -/
theorem remMap_contDiff_of_rem {N : ℕ} [NeZero N] {S : SeqDom} (Z : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (b : retainedTripleSetRows (S := S) Z)
    (h : AnalyticAt ℂ (fun A => retainedTripleSetRemainder Z U A b) 0) :
    ContDiffAt ℂ 2 (PairConcrete.remMap S (fun _ => True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U b.val) 0 := by
  have hac : ((b.val.ac : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 b.val.ac_pos.ne'
  have e : PairConcrete.remMap S (fun _ => True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U b.val =
      fun A => ((b.val.ac : ℝ) : ℂ) • retainedTripleSetRemainder Z U A b +
        RemainderLink.Lseq S (fun _ => True)
          (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U b.val A := by
    funext A
    unfold retainedTripleSetRemainder RemainderLink.Cseq
    rw [smul_smul, mul_inv_cancel₀ hac, one_smul, sub_add_cancel]
  rw [e]
  exact (((analyticAt_const (v := ((b.val.ac : ℝ) : ℂ)) (x := (0 : Form1 N (SequenceAverages.N0 S)))).smul h).add ((RemainderLink.Lseq S (fun _ => True)
    (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U b.val).analyticAt 0)).contDiffAt


variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- A site within `ℓ^∞`-distance `2` lies in the cube of a point. -/
theorem near_cube (x z : Fine) (h : Blocks.dinf z x ≤ 2) : S.ef z ∈ retainedTripleSetCube (S.ef x) := by
  show dist (S.ef z) (S.ef x) ≤ 8 * sp S.L S.k ((S.toContSeq).D.scale (S.ef x) + 1)
  rw [dist_ef_eq]
  have h2 : (Blocks.dinf z x : ℝ) ≤ 2 := by exact_mod_cast h
  have hsp : SequenceAverages.a0 S ≤ sp S.L S.k ((S.toContSeq).D.scale (S.ef x) + 1) := by
    have : SequenceAverages.a0 S = sp S.L S.k 0 := by unfold sp; simp [SequenceAverages.a0]
    rw [this]; exact sp_le_of_le (Nat.zero_le _)
  have ha0 := (SequenceAverages.a0_pos S).le
  nlinarith only [h2, hsp, ha0]

/-- **The current is local**: the `C`-parts of the compressed currents of two quadruples which agree on `C` agree. -/
theorem pf_source_formP {G : GaugeGroup N} (hG : G.LieInput) {Z C : Set Torus} (hg : LocGeom (S := S) Z C)
    {Φ Φ' : Quad S N} (hΦ : Φ.EqOn Φ' (S.ef ⁻¹' C)) :
    formP C (retainedTripleCompress hG Z (retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p))).val =
      formP C (retainedTripleCompress hG Z (retainedTripleSource Φ'.U (Φ'.K, Φ'.ψ, Φ'.p))).val := by
  rw [formP_compress hG hg.zc, formP_compress hG hg.zc]
  have hin : ∀ x : Fine, S.ef x ∈ retainedTripleSetEnlargement (Z ∩ C) → ∀ z : Fine, Blocks.dinf z x ≤ 2 →
      S.ef z ∈ C := fun x hx z hz => hg.encP _ hx z (near_cube x z hz)
  have h1 : ∀ x : Fine, ∀ μ : Fin 4, Blocks.dinf (x + unit _ μ) x ≤ 2 := fun x μ =>
    (dinf_add_unit x μ).trans (by norm_num)
  have h0 : ∀ x : Fine, Blocks.dinf x x ≤ 2 := fun x => by rw [SFBounds.dinf_self'']; omega
  have h2 : ∀ x : Fine, ∀ μ ν : Fin 4, Blocks.dinf (x + unit _ μ + unit _ ν) x ≤ 2 := fun x μ ν => by
    have ha := dinf_add_unit (x + unit _ μ) ν
    have hb := dinf_add_unit x μ
    have ht := Blocks.dinf_triangle (x + unit _ μ + unit _ ν) (x + unit _ μ) x
    omega
  have h := retainedTripleSet_current_congr hG (Z := Z ∩ C) (Y := {y | y ∈ Set.range S.ef → y ∈ C})
    (fun x hx y hy ⟨z, hz⟩ => hz ▸ hg.encP x hx z (hz ▸ hy)) Φ.U Φ'.U
    (fun i x hx => (hΦ.2.1 i x (hx.1 ⟨x, rfl⟩) (hx.2 ⟨_, rfl⟩)).1) (Φ.K, Φ.ψ, Φ.p) (Φ'.K, Φ'.ψ, Φ'.p)
    (fun i j x hx => hΦ.2.2 i j x (hin x hx x (h0 x)) (hin x hx _ (h1 x i)) (hin x hx _ (h1 x j))
      (hin x hx _ (h2 x i j)))
    (fun x hx => hΦ.1 x (hin x hx x (h0 x)))
    (fun i x hx => (hΦ.2.1 i x (hin x hx x (h0 x)) (hin x hx _ (h1 x i))).2)
  rw [h]

variable {G : GaugeGroup N} (hG : G.LieInput) (h4L : 4 < S.L) (hM3 : 3 ≤ S.mM)
  (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM4 : 4 * (S.L : ℝ) + 2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
  {m n : ℕ} (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
  (hmn : m + n ≤ S.mT + S.k) {Yc : Set (Tor (ellT S.L S.mT))} {κp : ℝ} (hκp : 0 ≤ κp) {β : ℝ} (hβ : 0 ≤ β)
  {B δ θ : ℝ} (hδ : 0 < δ) (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m)
  (hlog : 4 * 3 * Real.log S.L ≤ δ / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hr : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hθ0 : 0 ≤ θ)
  (hθ : θ ≤ δ / 2 / 2) {ccube cE γ : ℝ} {RX : ℕ}
  (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) (h10 : 10 < S.L ^ S.mT) (hc0 : 0 ≤ ccube)
  {IH : Type} {ωH : IH → RWalk hD RW} {bH : IH → ℝ} {KH : IH → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (hHf : IsWalkFamily G (dataKind S) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B (-1) δ ωH bH KH)
  (hHL : LieValued G KH) (hHV : ∀ i Φ f μ x, x ∉ enl (ωH i).first.1 0 → KH i Φ f μ x = 0)
  (hHr : ∀ i, (ωH i).first.2 = 0)
  {I0 : Type} {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (h0f : IsWalkFamily G (dataKind S) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B (-1) δ ω0 b0 K0)
  (h0L : LieValued G K0) (h0V : ∀ i Φ f μ x, x ∉ enl (ω0 i).first.1 0 → K0 i Φ f μ x = 0)
  (h0r : ∀ i, (ω0 i).first.2 = 0)
  {IT : Type} {ωT : IT → RWalk hD RW} {bT : IT → ℝ} {KT : IT → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (hTf : IsWalkFamily G (divKind β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B 1 δ ωT bT KT)
  (hTL : LieValued G KT) (hTV : ∀ i Φ f μ x, x ∉ enl (ωT i).first.1 0 → KT i Φ f μ x = 0)
  (hTr : ∀ i, (ωT i).first.2 = 0) (hTl : ∀ i, (ωT i).last.2 = 0)
  (hTfac : ∃ K' : IT → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S), (∀ i Φ, KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap
      (fSource Φ.U))) ∧ ∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
        (∀ μ x, x ∈ enl (ωT i).last.1 0 → x ∈ bondsOf Ω μ) →
          (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)

include hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r
  hTf hTL hTV hTr hTl hTfac


/-- **The canonical triple at an admissible quadruple is block-diagonal** with respect to a set splitting `Y(σ)`. -/
theorem pf_blocks {σ : Finset Torus} {U : Config N (SequenceAverages.N0 S)} {t : σ → ℂ} {v : Q4}
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp) (hBpos : 0 < B) {BT : ℝ}
    (hBT : (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * (Real.exp (16 * κp) * countND RW * B) *
        (Real.exp (16 * S.L * ccube) + 2)) ≤ BT) {C : Set Torus}
    (hsplit : SplitBy (hD := hD) (RW := RW) (YSigma (S := S) m n Yc σ) (S.ef ⁻¹' C)) :
    let Zs := ZSigma hD m n Yc σ
    let op := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)
    (∀ ν, formP C (op.H ν).val = (op.H (rowP Zs C ν)).val) ∧
      (∀ ν, formP C (op.H₀ ν).val = (op.H₀ (rowP Zs C ν)).val) ∧
      (∀ g, formP C (op.green g).val = (op.green (spaceP hG Zs C g)).val) := by
  intro Zs op
  obtain ⟨hH1, hH01, hg1, -⟩ := pf_ops_good0 hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12
    h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm ht hBpos hBT
  set s := extendParam σ t
  have hpos : 0 < piSide (S := S) m n := by
    have := S.Lpos
    exact mul_pos (by positivity) (Lattices.sp_pos (k := S.k) S.Lpos n)
  obtain ⟨hs, hs0⟩ := pf_params (m := m) (n := n) (Yc := Yc) (κp := κp) ht
  have hX : ∀ {I : Type} (ω : I → RWalk hD RW) ι, walkParam m n Yc s (ω ι) ≠ 0 →
      (ω ι).X ⊆ YSigma (S := S) m n Yc σ := fun ω ι h => X_sub_YSigma_of_ne hmn hpos hs0 (ω ι) h
  have hpw : ∀ {I : Type} (ω : I → RWalk hD RW) ι y y', ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤
      Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y') := fun ω ι y y' =>
    parameter_walks_T hD h4L hMw hn hmn Yc s hκp hδ hδM hs (ω ι) y y'
  have dk := dataKind_isBlockNorm (N := N) S (CoreLean.WalkFamilies.L_le_RM hR)
  have fk := fieldKind1_isBlockNorm (N := N) (S := S) β
  have dvk := divKind_isBlockNorm (N := N) (S := S) β
  have hsH := (param_block_bound hsep hHf dk fk dataKind_isSeminormKind (fieldKind1_isSeminormKind β) hδ (hpw ωH)
    (show ParamDefined (S := S) m n Yc (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ωH s _
      (Quad.move U v) from ⟨hadm, hX ωH⟩)).1
  have hs0' := (param_block_bound hsep h0f dk fk dataKind_isSeminormKind (fieldKind1_isSeminormKind β) hδ (hpw ω0)
    (show ParamDefined (S := S) m n Yc (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ω0 s _
      (Quad.move U v) from ⟨hadm, hX ω0⟩)).1
  have hsT := (param_block_bound hsep hTf dvk fk (divKind_isSeminormKind β) (fieldKind1_isSeminormKind β) hδ
    (hpw ωT) (show ParamDefined (S := S) m n Yc (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ωT s _
      (Quad.move U v) from ⟨hadm, hX ωT⟩)).1
  have hdef : ∀ {I : Type} (ω : I → RWalk hD RW) ι, walkParam m n Yc s (ω ι) ≠ 0 →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (ω ι).X (Quad.move U v) ∧
        ((ω ι).X ⊆ S.ef ⁻¹' C ∨ Disjoint (ω ι).X (S.ef ⁻¹' C)) := fun ω ι h =>
    ⟨hadm.mono (hX ω ι h), walk_side hsplit (ω ι) (hX ω ι h)⟩
  refine ⟨fun ν => ?_, fun ν => ?_, fun g => ?_⟩
  · rw [hH1 ν, hH1 (rowP Zs C ν), extRows_rowP]
    exact opParam_formP hHf hHV C (dataP C) (fun X f h => dataP_rest_in C X h f) (fun X f h => dataP_rest_out C X h f) m n Yc s _ (hdef ωH) _ (hsH _)
  · rw [hH01 ν, hH01 (rowP Zs C ν), extRows_rowP]
    exact opParam_formP h0f h0V C (dataP C) (fun X f h => dataP_rest_in C X h f) (fun X f h => dataP_rest_out C X h f) m n Yc s _ (hdef ω0) _ (hs0' _)
  · rw [hg1 g, hg1 (spaceP hG Zs C g)]
    show formP C (opParam m n Yc ωT KT s _ (0, 0, g.val)) = opParam m n Yc ωT KT s _ (0, 0, formP C g.val)
    rw [← divP_zero_zero]
    exact opParam_formP hTf hTV C (divP C) (fun X f h => divP_rest_in β C X h f) (fun X f h => divP_rest_out β C X h f) m n Yc s _ (hdef ωT) _ (hsT _)

/-- **The `C`-blocks of the canonical triples of two quadruples which agree on `C`, with parameters which agree on the
cells meeting `C`, are equal.** -/
theorem pf_blocksC {σ : Finset Torus} {U U' : Config N (SequenceAverages.N0 S)} {t t' : σ → ℂ} {v v' : Q4}
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v))
    (hadm' : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U' v')) (ht : ∀ c, ‖t c‖ < Real.exp κp) (ht' : ∀ c, ‖t' c‖ < Real.exp κp)
    (hBpos : 0 < B) {BT : ℝ}
    (hBT : (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * (Real.exp (16 * κp) * countND RW * B) *
        (Real.exp (16 * S.L * ccube) + 2)) ≤ BT) {C : Set Torus}
    (hsplit : SplitBy (hD := hD) (RW := RW) (YSigma (S := S) m n Yc σ) (S.ef ⁻¹' C))
    (hΦ : (Quad.move U v).EqOn (Quad.move U' v') (S.ef ⁻¹' C))
    (hs : ∀ c ∈ paramCubes (S := S) m n Yc,
      (∃ x : Fine, S.ef x ∈ C ∧ S.ef x ∈ cell (piSide (S := S) m n) c) → extendParam σ t c = extendParam σ t' c) :
    let Zs := ZSigma hD m n Yc σ
    let op := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)
    let op' := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t') (Quad.move U' v')
    (∀ ν, (op'.H (rowP Zs C ν)).val = (op.H (rowP Zs C ν)).val) ∧
      (∀ ν, (op'.H₀ (rowP Zs C ν)).val = (op.H₀ (rowP Zs C ν)).val) ∧
      (∀ g, (op'.green (spaceP hG Zs C g)).val = (op.green (spaceP hG Zs C g)).val) := by
  intro Zs op op'
  obtain ⟨hH1, hH01, hg1, -⟩ := pf_ops_good0 hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12
    h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm ht hBpos hBT
  obtain ⟨hH2, hH02, hg2, -⟩ := pf_ops_good0 hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12
    h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm' ht' hBpos hBT
  have hpos : 0 < piSide (S := S) m n := by
    have := S.Lpos
    exact mul_pos (by positivity) (Lattices.sp_pos (k := S.k) S.Lpos n)
  have hs0 := (pf_params (m := m) (n := n) (Yc := Yc) (κp := κp) ht).2
  have hs0' := (pf_params (m := m) (n := n) (Yc := Yc) (κp := κp) ht').2
  have hdef : ∀ {I : Type} (ω : I → RWalk hD RW) ι, walkParam m n Yc (extendParam σ t) (ω ι) ≠ 0 →
      (ω ι).X ⊆ YSigma (S := S) m n Yc σ ∧
        Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (ω ι).X (Quad.move U v) :=
    fun ω ι h => ⟨X_sub_YSigma_of_ne hmn hpos hs0 (ω ι) h, hadm.mono (X_sub_YSigma_of_ne hmn hpos hs0 (ω ι) h)⟩
  have hdef' : ∀ {I : Type} (ω : I → RWalk hD RW) ι, walkParam m n Yc (extendParam σ t') (ω ι) ≠ 0 →
      (ω ι).X ⊆ YSigma (S := S) m n Yc σ ∧
        Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (ω ι).X (Quad.move U' v') :=
    fun ω ι h => ⟨X_sub_YSigma_of_ne hmn hpos hs0' (ω ι) h, hadm'.mono (X_sub_YSigma_of_ne hmn hpos hs0' (ω ι) h)⟩
  refine ⟨fun ν => ?_, fun ν => ?_, fun g => ?_⟩
  · rw [hH2 (rowP Zs C ν), hH1 (rowP Zs C ν), extRows_rowP]
    exact (opParam_congr_C hHf C (dataP C) (fun X f h => dataP_rest_out C X h f) hmn hsplit hs hΦ (hdef ωH) (hdef' ωH) _).symm
  · rw [hH02 (rowP Zs C ν), hH01 (rowP Zs C ν), extRows_rowP]
    exact (opParam_congr_C h0f C (dataP C) (fun X f h => dataP_rest_out C X h f) hmn hsplit hs hΦ (hdef ω0) (hdef' ω0) _).symm
  · rw [hg2 (spaceP hG Zs C g), hg1 (spaceP hG Zs C g)]
    show opParam m n Yc ωT KT (extendParam σ t') _ (0, 0, formP C g.val) =
      opParam m n Yc ωT KT (extendParam σ t) _ (0, 0, formP C g.val)
    rw [← divP_zero_zero]
    exact (opParam_congr_C hTf C (divP C) (fun X f h => divP_rest_out β C X h f) hmn hsplit hs hΦ (hdef ωT) (hdef' ωT) _).symm

/-- **`prop:parameter-field`(iv)**: for a set `C` splitting `Y(σ)` (a union of connected components of `Y(σ)`), two
quadruples admissible on `Y(σ)` which agree on `C`, parameters which agree on the cells meeting `C`, and data with
equal rows in `C`, the values of `ℋ_n` at the bonds starting in `C` agree, for lifts of the data and forces in the balls
of the fixed points. -/
theorem paramField_local (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
    (hloc : IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β))
    {cPair cAvg c₆ BT B' c₄ κ κ' a₅ C₇ : ℝ}
    (hinst : TripleSetInst hG S.L β θ cPair cAvg c₆ BT B' c₄ κ κ' a₅ C₇) (hBpos : 0 < B)
    (hBT : (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * (Real.exp (16 * κp) * countND RW * B) *
        (Real.exp (16 * S.L * ccube) + 2)) ≤ BT)
    (P : RetainedPropagatorCorollaryParameters S.L) {θb ϱ : ℝ}
    (hGeo : RetainedTripleSetGeometry (Set.univ : Set Torus) P θb ϱ θ) (hPm : P.size.m₁ ≤ S.mM)
    (hR' : 12 * S.L ≤ S.R) (hc512 : ccube ≤ 1 / 512) (hc2 : 32 * (S.L : ℝ) ^ 2 * ccube ≤ 1)
    (hcP1 : 10 * (S.L : ℝ) ^ 2 * ccube ≤ cPair) (hcP2 : (S.L : ℝ) ^ 2 * ccube ≤ cPair)
    (hcA1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cAvg) (hcA2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cAvg)
    (hc6 : Real.sqrt N * (10 * (S.L : ℝ) ^ 2 * ccube) + 10 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * ccube) ≤
      c₆ / (S.L : ℝ) ^ 2)
    (hγ0 : 0 ≤ γ) (hγC : 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ ≤ min 1 (1 / C₇))
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B')
    {cL cJ rJ : ℝ} (hLev : PFLevelConsts G S.L cL) (hRow : PFRowConsts G S.L cJ rJ) (hrJ : 0 < rJ)
    (hcL1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cL) (hcL2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cL)
    (hcJ1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cJ) (hcJ2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cJ)
    {σ : Finset Torus} (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    {U U' : Config N (SequenceAverages.N0 S)} {t t' : σ → ℂ} {v v' : Q4}
    (hv : LieCQuad G v) (hv' : LieCQuad G v')
    (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) (hskew' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v))
    (hadm' : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U' v'))
    (ht : ∀ c, ‖t c‖ < Real.exp κp) (ht' : ∀ c, ‖t' c‖ < Real.exp κp) {C : Set Torus}
    (hsplit : SplitBy (hD := hD) (RW := RW) (YSigma (S := S) m n Yc σ) (S.ef ⁻¹' C))
    (hΦ : (Quad.move U v).EqOn (Quad.move U' v') (S.ef ⁻¹' C))
    (hs : ∀ c ∈ paramCubes (S := S) m n Yc,
      (∃ x : Fine, S.ef x ∈ C ∧ S.ef x ∈ cell (piSide (S := S) m n) c) → extendParam σ t c = extendParam σ t' c)
    (𝔟 𝔟' : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat)
    (h𝔟 : rowP (ZSigma hD m n Yc σ) C 𝔟 = rowP (ZSigma hD m n Yc σ) C 𝔟') :
    let Zs := ZSigma hD m n Yc σ
    let Φ := Quad.move U v
    let Φ' := Quad.move U' v'
    let op := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) Φ
    let op' := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t') Φ'
    let f₀ := op.green (retainedTripleCompress hG Zs (retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p)))
    let f₀' := op'.green (retainedTripleCompress hG Zs (retainedTripleSource Φ'.U (Φ'.K, Φ'.ψ, Φ'.p)))
    landauFieldNorm Φ.U (fun _ => 1) (op.H₀ 𝔟).val ≤ a₅ → landauFieldNorm Φ.U (fun _ => 1) f₀.val ≤ a₅ / 4 →
    landauFieldNorm Φ'.U (fun _ => 1) (op'.H₀ 𝔟').val ≤ a₅ → landauFieldNorm Φ'.U (fun _ => 1) f₀'.val ≤ a₅ / 4 →
    formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ t') Φ' 𝔟').val =
      formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ t) Φ 𝔟).val := by
  intro Zs Φ Φ' op op' f₀ f₀' hB hf hB' hf'
  obtain ⟨D, -, hFPD⟩ := pf_fixedPoints_at hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10
    hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR'
    hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hadm ht
  obtain ⟨D', -, hFPD'⟩ := pf_fixedPoints_at hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10
    hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR'
    hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv' hskew' hadm' ht'
  obtain ⟨hHb, hH₀b, hGP⟩ := pf_blocks hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0
    hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm ht hBpos hBT hsplit
  obtain ⟨hHb', hH₀b', hGP'⟩ := pf_blocks hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0
    hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm' ht' hBpos hBT hsplit
  obtain ⟨hHC, hH₀C, hGC⟩ := pf_blocksC hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0
    hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm hadm' ht ht' hBpos hBT hsplit hΦ hs
  have hg := locGeom_of_split hsplit hR' h12
  have hV : ∀ i x, S.ef x ∈ C → S.ef (x + unit _ i) ∈ C → Φ'.U i x = Φ.U i x :=
    fun i x h1 h2 => (hΦ.2.1 i x h1 h2).1.symm
  have hm : 2 ≤ S.mM := by omega
  have hnl := CoreLean.SFBounds.hn_of_mM S hm
  have hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    have h : (2 * S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by push_cast at hRM4 ⊢; linarith only [hRM4]
    exact_mod_cast h
  have h2 : ∀ b : retainedTripleSetRows Zs, ContDiffAt ℂ 2 (PairConcrete.remMap S (fun _ => True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U b.val) 0 := fun b =>
    remMap_contDiff_of_rem Zs Φ.U b ((pf_rows_at hLev hRow hrJ hM3 hRM4 hR' h12 hc512 hc0 hcL1 hcL2 hcJ1 hcJ2
      hadm).2 b 0 fun e _ => by simp only [Pi.zero_apply, norm_zero, mul_zero]; exact hrJ.le)
  have h2' : ∀ b : retainedTripleSetRows Zs, ContDiffAt ℂ 2 (PairConcrete.remMap S (fun _ => True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ'.U b.val) 0 := fun b =>
    remMap_contDiff_of_rem Zs Φ'.U b ((pf_rows_at hLev hRow hrJ hM3 hRM4 hR' h12 hc512 hc0 hcL1 hcL2 hcJ1 hcJ2
      hadm').2 b 0 fun e _ => by simp only [Pi.zero_apply, norm_zero, mul_zero]; exact hrJ.le)
  have hJ := pf_source_formP hG hg hΦ
  have hff : formP C f₀.val = formP C f₀'.val := (green_formP C hGP hGP' hGC hJ).symm
  exact tripleSolCan_local_geom (q₀ := (0 : ℂ)) (V := fun _ => Φ.U) (V' := fun _ => Φ'.U)
    (s := fun _ => v.2) (s' := fun _ => v'.2) (op := fun _ => op) (op' := fun _ => op')
    hg hFPD hFPD' ha₅ h4 hV hnl hRMn h2 h2' hHb hHb' hHC hH₀b hH₀b' hH₀C hGP hGP' hGC hJ 𝔟 𝔟' h𝔟 f₀ f₀' hff
    hB hf hB' hf'

end WalkFamilies
end CoreLean
