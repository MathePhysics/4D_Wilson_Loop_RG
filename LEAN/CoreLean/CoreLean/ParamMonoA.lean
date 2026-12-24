module

public import CoreLean.ParamLocT
public import CoreLean.ParamFinalH

@[expose] public section

/-!
# The function with parameters does not depend on the set with which it is formed, A: the operators

FINDINGS F597: for `σ' ⊆ σ` and parameters `t` on `σ` which vanish off `σ'`, the operators with parameters formed on
`Z(σ)` and on `Z(σ')` agree. Every walk term with `s_ω ≠ 0` has `X(ω) ⊆ Y(σ')` (`X_sub_YSigma_of_ne`); its first cube has
the radius `0`, so its values lie in `□̃₀⁰ ⊆ Z(σ')`, and its last cube satisfies `□̃_m⁹ ⊆ Y(σ')`, so the data it reads
(`prop:parameter-field`(i): at the rows `c` with `c₋` in `□̃_m⁰`, F592) and the forms it reads (`□̃_m⁰`, radius `0`) lie in
`Z(σ')`.
* `extendParam_restrict`, `YSigma_mono`, `ZSigma_mono`, `rowRes`, `extRows_rowRes`, `walk_last_enl0_sub_Z`,
  `mono_ops`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology


variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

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
  (hHread : ∀ j Φ (f f' : LBond S → Matrix (Fin N) (Fin N) ℂ),
    (∀ c : LBond S, cm c ∈ enl (ωH j).last.1 0 → f c = f' c) → KH j Φ f = KH j Φ f')
  (h0read : ∀ j Φ (f f' : LBond S → Matrix (Fin N) (Fin N) ℂ),
    (∀ c : LBond S, cm c ∈ enl (ω0 j).last.1 0 → f c = f' c) → K0 j Φ f = K0 j Φ f')

omit [NeZero N] in
/-- The parameters on `σ` which vanish off `σ'` are those on `σ'`. -/
theorem extendParam_restrict {σ σ' : Finset Torus} (hσ : σ' ⊆ σ) (t : σ → ℂ)
    (ht : ∀ c : σ, c.val ∉ σ' → t c = 0) :
    extendParam σ t = extendParam σ' (fun c => t ⟨c.val, hσ c.prop⟩) := by
  funext c
  by_cases h' : c ∈ σ'
  · simp [extendParam, h', hσ h']
  · by_cases h : c ∈ σ
    · simp only [extendParam, h, h', dite_true, dite_false]
      exact ht ⟨c, h⟩ h'
    · simp [extendParam, h, h']

omit [NeZero N] in
theorem YSigma_mono {m n : ℕ} {Yc σ σ' : Set Torus} (h : σ' ⊆ σ) :
    YSigma (S := S) m n Yc σ' ⊆ YSigma (S := S) m n Yc σ := by
  intro x hx
  simp only [YSigma, Set.mem_preimage, Set.mem_union, Set.mem_iUnion] at hx ⊢
  rcases hx with hx | ⟨c, hc, hx⟩
  · exact Or.inl hx
  · exact Or.inr ⟨c, h hc, hx⟩

omit [NeZero N] in
theorem ZSigma_mono {m n : ℕ} {Yc σ σ' : Set Torus} (h : σ' ⊆ σ) :
    ZSigma hD m n Yc σ' ⊆ ZSigma hD m n Yc σ := by
  rintro t ⟨q, hq, hY, x, hx, rfl⟩
  exact ⟨q, hq, hY.trans (YSigma_mono h), x, hx, rfl⟩

/-- The rows of `Z(σ')` of data on the rows of `Z(σ)`. -/
def rowRes {Z Z' : Set Torus} (h : Z' ⊆ Z) (ν : retainedTripleSetRows (S := S) Z → Mat) :
    retainedTripleSetRows (S := S) Z' → Mat :=
  fun c => ν ⟨c.val, h c.prop⟩

omit [NeZero N] in
theorem extRows_rowRes {Z Z' : Set Torus} (h : Z' ⊆ Z) (ν : retainedTripleSetRows (S := S) Z → Mat) (c : LBond S) :
    extRows Z' (rowRes h ν) c = if c.1.2.1 ∈ Z' then extRows Z ν c else 0 := by
  by_cases hc : c.1.2.1 ∈ Z'
  · have hc' : c ∈ retainedTripleSetRows (S := S) Z' := hc
    have hcZ : c ∈ retainedTripleSetRows (S := S) Z := h hc
    simp [extRows, hc', hcZ, hc, rowRes]
  · have hc' : c ∉ retainedTripleSetRows (S := S) Z' := hc
    simp [extRows, hc', hc]

omit [NeZero N] in
/-- The cube `□̃_m⁰` of the last cube of a walk in `Y(σ')` lies in `Z(σ')`. -/
theorem walk_last_enl0_sub_Z {m n : ℕ} {Yc σ : Set Torus} (ω : RWalk hD RW)
    (hX : ω.X ⊆ YSigma (S := S) m n Yc σ) : enl ω.last.1 0 ⊆ S.ef ⁻¹' ZSigma hD m n Yc σ := by
  have h9 : enl ω.last.1 9 ⊆ YSigma (S := S) m n Yc σ :=
    ((enl_mono _ (by omega)).trans (enl_sub_X ω (List.getLast_mem ω.ne))).trans hX
  exact (enl_mono _ (by omega)).trans (enl4_sub_Z (ω.mem _ (List.getLast_mem ω.ne)).1 h9)

omit [NeZero N] in
/-- A walk in `Y(σ')` with the last cube `□_m`: its last cube satisfies `□̃_m⁹ ⊆ Y(σ')`. -/
theorem walk_last_enl9 {m n : ℕ} {Yc σ : Set Torus} (ω : RWalk hD RW)
    (hX : ω.X ⊆ YSigma (S := S) m n Yc σ) : enl ω.last.1 9 ⊆ YSigma (S := S) m n Yc σ :=
  ((enl_mono _ (by omega)).trans (enl_sub_X ω (List.getLast_mem ω.ne))).trans hX

/-- An operator with parameters reads its argument through `π` if every term with a nonzero parameter does. -/
theorem opParam_congr_arg {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {I : Type*} {m n : ℕ} {Yc' : Set Torus} (ω : I → RWalk hD RW) (K : I → Quad S N → E₁ →L[ℂ] E₂)
    (s : Torus → ℂ) (Φ : Quad S N) (f f' : E₁) (h : ∀ ι, walkParam m n Yc' s (ω ι) ≠ 0 → K ι Φ f = K ι Φ f') :
    opParam m n Yc' ω K s Φ f = opParam m n Yc' ω K s Φ f' := by
  unfold opParam
  congr 1
  funext ι
  by_cases hw : walkParam m n Yc' s (ω ι) = 0
  · simp [hw]
  · rw [h ι hw]

include hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r
  hTf hTL hTV hTr hTl hTfac hHread h0read

/-- **The operators with parameters on `Z(σ)` and on `Z(σ')` agree** for parameters on `σ` which vanish off `σ' ⊆ σ`:
`H(s)ν = H(s)(ν|_{Z(σ')})`, `H₀(s)ν = H₀(s)(ν|_{Z(σ')})`, `G̃(s)g = G̃(s)π_{Z(σ')}g`. -/
theorem mono_ops {σ σ' : Finset Torus} (hσ : σ' ⊆ σ) {U : Config N (SequenceAverages.N0 S)} {t : σ → ℂ} {v : Q4}
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp) (ht0 : ∀ c : σ, c.val ∉ σ' → t c = 0) (hBpos : 0 < B)
    {BT : ℝ}
    (hBT : (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * (Real.exp (16 * κp) * countND RW * B) *
        (Real.exp (16 * S.L * ccube) + 2)) ≤ BT) :
    let hZ : ZSigma hD m n Yc σ' ⊆ ZSigma hD m n Yc σ := ZSigma_mono (Finset.coe_subset.2 hσ)
    let op := paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)
    let op' := paramTripleOps hG (ZSigma hD m n Yc σ') m n Yc ωH KH ω0 K0 ωT KT
      (extendParam σ' (fun c => t ⟨c.val, hσ c.prop⟩)) (Quad.move U v)
    (∀ ν, (op.H ν).val = (op'.H (rowRes hZ ν)).val) ∧ (∀ ν, (op.H₀ ν).val = (op'.H₀ (rowRes hZ ν)).val) ∧
      ∀ g, (op.green g).val = (op'.green (retainedTripleCompress hG (ZSigma hD m n Yc σ') g.val)).val := by
  intro hZ op op'
  set t' : σ' → ℂ := fun c => t ⟨c.val, hσ c.prop⟩ with ht'def
  have ht' : ∀ c, ‖t' c‖ < Real.exp κp := fun c => ht _
  have hadm' := hadm.mono (YSigma_mono (S := S) (m := m) (n := n) (Yc := Yc) (Finset.coe_subset.2 hσ))
  obtain ⟨hH1, hH01, hg1, -⟩ := pf_ops_good0 hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12
    h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm ht hBpos hBT
  obtain ⟨hH2, hH02, hg2, -⟩ := pf_ops_good0 hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12
    h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm' ht' hBpos hBT
  have hs : extendParam σ t = extendParam σ' t' := extendParam_restrict hσ t ht0
  have hpos : 0 < piSide (S := S) m n := by
    have := S.Lpos
    exact mul_pos (by positivity) (Lattices.sp_pos (k := S.k) S.Lpos n)
  have hs0 := (pf_params (m := m) (n := n) (Yc := Yc) (κp := κp) ht').2
  have hX : ∀ {I : Type} (ω : I → RWalk hD RW) ι, walkParam m n Yc (extendParam σ' t') (ω ι) ≠ 0 →
      (ω ι).X ⊆ YSigma (S := S) m n Yc σ' := fun ω ι h => X_sub_YSigma_of_ne hmn hpos hs0 (ω ι) h
  -- the data read by a term at the rows of its last cube
  have hrows : ∀ {I : Type} (ω : I → RWalk hD RW) ι, walkParam m n Yc (extendParam σ' t') (ω ι) ≠ 0 →
      ∀ (ν : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) (c : LBond S), cm c ∈ enl (ω ι).last.1 0 →
        extRows (ZSigma hD m n Yc σ) ν c = extRows (ZSigma hD m n Yc σ') (rowRes hZ ν) c := by
    intro I ω ι h ν c hc
    have hc' : c.1.2.1 ∈ ZSigma hD m n Yc σ' := by
      have := walk_last_enl0_sub_Z (ω ι) (hX ω ι h) hc
      rwa [Set.mem_preimage, BlockFormDirichlet.LayerBump.ef_initialFine] at this
    rw [extRows_rowRes, if_pos hc']
  refine ⟨fun ν => ?_, fun ν => ?_, fun g => ?_⟩
  · rw [hH1 ν, hH2, hs]
    exact opParam_congr_arg ωH KH _ _ _ _ fun ι h => hHread ι _ _ _ (hrows ωH ι h ν)
  · rw [hH01 ν, hH02, hs]
    exact opParam_congr_arg ω0 K0 _ _ _ _ fun ι h => h0read ι _ _ _ (hrows ω0 ι h ν)
  · rw [hg1 g, hg2, hs]
    obtain ⟨K', hK'1, hK'2⟩ := hTfac
    refine opParam_congr_arg ωT KT _ _ _ _ fun ι h => ?_
    have hΩ : ∀ μ x, x ∈ enl (ωT ι).last.1 0 → x ∈ bondsOf (S.ef ⁻¹' ZSigma hD m n Yc σ') μ := fun μ x hx =>
      bonds_enl0_sub_Z hM3 (ωT ι |>.mem _ (List.getLast_mem (ωT ι).ne)).1 (walk_last_enl9 (ωT ι) (hX ωT ι h)) μ hx
    have hfs : ∀ f : F1, fSource (Quad.move U v).U ((0 : Form2 N (SequenceAverages.N0 S)),
        (0 : Form0 N (SequenceAverages.N0 S)), f) = f := fun f => by simp [fSource]
    rw [hK'1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      hfs, hfs]
    conv_lhs => rw [← hK'2 ι _ _ hΩ]
    rfl

end WalkFamilies
end CoreLean
