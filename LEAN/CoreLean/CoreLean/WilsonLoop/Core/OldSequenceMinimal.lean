module

public import CoreLean.RAF28
public import CoreLean.RAF34
public import CoreLean.WilsonLoop.Core.SupportStepData
public import CoreLean.WilsonLoop.Core.StepUnitData

@[expose] public section

/-!
# The minimal configurations of the old sequence of a step

Core (`BALABAN_CORE.tex`), `prop:action-fluctuation`: `U_n(V_n)` is a minimal configuration of the old sequence for the data with the field
`e^{iB'}V^{(n)}` at scale `n`. For a sequence of domains `D` and a support `W` the minimal fields on `W` of the truncated sequence for such data are the
`SupportedMinimalField`s of the old sequence for `movedData`.

* `DomainSeq.supportedMinimalField_of_eq`: minimal fields on a support, for a sequence `T` which equals `D.toSeqDom`.
* `DomainSeq.supportedMinimalField_movedData`: the minimal fields for the moved data.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open MultiscaleAverages Lattices SequenceIndex SequenceAverages RetainedGauge RetainedUnit RetainedVariational SeqDom BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A minimal field on a support reads the data on the bonds in the support only. -/
theorem _root_.CoreLean.RetainedVariational.SupportedMinimalField.congr_data {T : SeqDom} {hG : G.LieInput}
    {W : Set (Site (SequenceAverages.N0 T))} {ε : ℝ} {V V' : LBond T → GLN} {U : SupportedConfig T W N} (h : SupportedMinimalField T hG W ε V U)
    (hV : ∀ c ∈ retainedLayerBonds T (T.ef '' W), V c = V' c) : SupportedMinimalField T hG W ε V' U := by
  have e : SupportedDataFibre T W V = SupportedDataFibre T W V' :=
    Set.ext fun U ↦ forall₂_congr fun c hc ↦ by rw [hV c hc]
  unfold SupportedMinimalField at h ⊢
  rwa [e] at h

omit [NeZero N] in
/-- The data of the old sequence on the layers `j < n`. -/
theorem _root_.CoreLean.RetainedUnit.oldData_of_lt {T : SeqDom} {n : ℕ} (V : LBond T → GLN) (Vn : Config N (nn (hS T) T.mT T.k n)) (c : LBond (oldSeq T n))
    (h : c.scale < n) : oldData T n V Vn c = V ⟨c.val, isLayerBond_of_oldSeq_lt T c.val c.property h⟩ := by
  unfold oldData
  exact dite_eq_left h

omit [NeZero N] in
/-- The data of the old sequence at scale `n`. -/
theorem _root_.CoreLean.RetainedUnit.oldData_of_not_lt {T : SeqDom} {n : ℕ} (V : LBond T → GLN) (Vn : Config N (nn (hS T) T.mT T.k n))
    (c : LBond (oldSeq T n)) (h : ¬c.scale < n) : oldData T n V Vn c = Vn c.val.2.2 (crd T n c.val.2.1) := by
  unfold oldData
  exact dite_eq_right h

namespace DomainSeq

variable [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

/-- **The minimal fields on a support for a sequence `T` which equals `D.toSeqDom`**, with data given bond by bond. -/
theorem supportedMinimalField_of_eq {T : SeqDom} (hT : T = D.toSeqDom) (hN : S.size = SequenceAverages.N0 T)
    (hn : ∀ j, j ≤ S.k → S.cellNum j = nn (hS T) T.mT T.k j) (hk : T.k = S.k) (hr : G.IsLogRadius r) (hG : G.LieInput) (hRM : 2 * S.L ≤ R * S.L ^ e)
    {W : Finset (Site S.size)} (hW : SupportCollar T (Site.cast hN '' (W : Set (Site S.size)))) {a : ℝ} (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L)
    {V : Data G S} {X : SupportField G W} (hX : IsMinimal hr D W hG a V X) (V₁ : LBond T → GLN)
    (hV : ∀ c ∈ retainedLayerBonds T (T.ef '' (Site.cast hN '' (W : Set (Site S.size)))),
      V₁ c = V c.scale c.1.2.2 ((crd T c.scale c.1.2.1).cast (hn c.scale (c.2.1.trans hk.le)).symm)) :
    SupportedMinimalField T hG (Site.cast hN '' (W : Set (Site S.size))) a V₁ (X.toSupported T hN) := by
  subst hT
  exact ((supportedMinimalField_toSupported_iff hr hRM hW hG ha hc).2 hX).congr_data fun c hcW ↦ (hV c hcW).symm

/-- **The averages of a field on a support for a sequence `T` which equals `D.toSeqDom`**: at a bond of a layer in the support they are the averages
`M^j` of the field, and the bond is a bond of the layer of `D`. -/
theorem layerData_of_eq {T : SeqDom} (hT : T = D.toSeqDom) (hN : S.size = SequenceAverages.N0 T)
    (hn : ∀ j, j ≤ S.k → S.cellNum j = nn (hS T) T.mT T.k j) (hk : T.k = S.k) (hr : G.IsLogRadius r) (hG : G.LieInput) (hRM : 2 * S.L ≤ R * S.L ^ e)
    {W : Finset (Site S.size)} (hW : SupportCollar T (Site.cast hN '' (W : Set (Site S.size)))) {a : ℝ} (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L)
    {F : SupportField G W} (hF : F ∈ regularFields D W hG a) (B : GField G S.size) (c : LBond T)
    (hcW : c ∈ retainedLayerBonds T (T.ef '' (Site.cast hN '' (W : Set (Site S.size))))) :
    ∃ (hj : c.scale ≤ S.k) (y : Site (S.cellNum c.scale)), (c.1.2.2, y) ∈ D.layerBonds c.scale hj ∧ (S.cells c.scale hj).centre y ∈ W ∧
      (S.cells c.scale hj).centre (y + unit _ c.1.2.2) ∈ W ∧ (crd T c.scale c.1.2.1).cast (hn c.scale hj).symm = y ∧
        layerData T ((F.extend 1).toConfig.cast hN) c = fieldAverage S hr c.scale hj (F.extend B) c.1.2.2 y := by
  subst hT
  have hb := D.mem_layerBonds_lbondSite c
  have hcb : D.toLBond c.2.1 (c.1.2.2, D.lbondSite c) hb = c := Subtype.ext (Prod.ext rfl (Prod.ext (D.emb_centre_lbondSite c) rfl))
  obtain ⟨hb₁, hb₂⟩ := (DomainSeq.toLBond_mem_retainedLayerBonds_iff c.2.1 _ hb).1 (Set.mem_of_eq_of_mem hcb hcW)
  refine ⟨c.2.1, D.lbondSite c, hb, hb₁, hb₂, rfl, ?_⟩
  have h := layerData_supportedConfigValue_toLBond hr hRM hW ((containsLayerBlocks_of_supportCollar hRM hW).extend_mem_layerAvgDomain hr hRM hG ha hc hF B)
    c.2.1 hb hb₁ hb₂
  rw [SupportField.supportedConfigValue_toSupported] at h
  exact (congrArg (fun c' ↦ layerData D.toSeqDom ((F.extend 1).toConfig.cast D.size_eq_N0) c') hcb.symm).trans h

variable (D) in
/-- **The minimal fields on a support for the data with a moved field at scale `n`** (Core, `prop:action-fluctuation`, "a minimal configuration of the
old sequence for the data with this field at scale `n`"): let `F` be a field on `W` in `𝔘_W(α)`, and let the data `V'` be the averages of `F` on the layers
`j < n` and `e^{iB}M^n(F)` at scale `n`, on the bonds in `W`. A minimal field on `W` of the truncated sequence for `V'` is a `SupportedMinimalField` of the
old sequence for `movedData`. -/
theorem supportedMinimalField_movedData {n : ℕ} (hr : G.IsLogRadius r) (hG : G.LieInput) (hRM : 2 * S.L ≤ R * S.L ^ e) {W : Finset (Site S.size)}
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))) {α : ℝ} (hα : 0 ≤ α) (hαc : α ≤ regAvgSmallConst G r S.L)
    {F : SupportField G W} (hF : F ∈ regularFields (D.truncate n) W hG α) (B₀ : GField G S.size) {V' : Data G S}
    {B : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hlt : ∀ j (hj : j ≤ S.k), j < n → ∀ b ∈ (D.truncate n).layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W → fieldAverage S hr j hj (F.extend B₀) b.1 b.2 = V' j b.1 b.2)
    (heq : ∀ hj : n ≤ S.k, ∀ b ∈ (D.truncate n).layerBonds n hj, (S.cells n hj).centre b.2 ∈ W → (S.cells n hj).centre (b.2 + unit _ b.1) ∈ W →
      ((V' n b.1 b.2 : G.carrier) : GLN) =
        expU (Complex.I • B b.1 (b.2.cast (D.cellNum_eq_nn hj))) * (fieldAverage S hr n hj (F.extend B₀) b.1 b.2 : G.carrier))
    {a : ℝ} (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L) {X : SupportField G W} (hX : IsMinimal hr (D.truncate n) W hG a V' X) :
    SupportedMinimalField (oldSeq D.toSeqDom n) hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) a
      (movedData D.toSeqDom n ((F.extend 1).toConfig.cast D.size_eq_N0) B) (X.toSupported (oldSeq D.toSeqDom n) (D.size_eq_N0_oldSeq n)) := by
  classical
  have hWn : SupportCollar (oldSeq D.toSeqDom n) (Site.cast (D.size_eq_N0_oldSeq n) '' (W : Set (Site S.size))) := fun x y hy h ↦ by
    refine hW x y ?_ h
    have hy' : y ∈ (if 1 ≤ n then D.toSeqDom.Ω 1 else ∅) := hy
    split_ifs at hy' with h1
    · exact hy'
    · exact absurd hy' (Set.notMem_empty y)
  refine supportedMinimalField_of_eq (D.oldSeq_toSeqDom n) (D.size_eq_N0_oldSeq n) (fun j hj ↦ D.cellNum_eq_nn hj) rfl hr hG hRM hWn ha hc hX _
    fun c hcW ↦ ?_
  obtain ⟨hj, y, hb, hb₁, hb₂, hy, hav⟩ := layerData_of_eq (D.oldSeq_toSeqDom n) (D.size_eq_N0_oldSeq n) (fun j hj ↦ D.cellNum_eq_nn hj) rfl hr hG hRM hWn
    hα hαc hF B₀ c hcW
  have hold := congrFun (layerData_oldSeq D.toSeqDom n ((F.extend 1).toConfig.cast D.size_eq_N0)) c
  rcases Nat.lt_or_ge c.scale n with h | h
  · have h1 : movedData D.toSeqDom n ((F.extend 1).toConfig.cast D.size_eq_N0) B c =
        layerData (oldSeq D.toSeqDom n) ((F.extend 1).toConfig.cast D.size_eq_N0) c := by
      refine Eq.trans ?_ hold.symm
      exact (oldData_of_lt _ _ c h).trans (oldData_of_lt _ _ c h).symm
    rw [h1, hy]
    exact hav.trans (congrArg Subtype.val (hlt _ hj h _ hb hb₁ hb₂))
  · have hjn : c.scale = n := le_antisymm (scale_oldSeq_le D.toSeqDom c) h
    obtain ⟨⟨j, z, μ⟩, hcL⟩ := c
    change j = n at hjn
    subst hjn
    have h1 : movedData D.toSeqDom j ((F.extend 1).toConfig.cast D.size_eq_N0) B ⟨(j, z, μ), hcL⟩ =
        expU (Complex.I • B μ (crd D.toSeqDom j z)) * layerData (oldSeq D.toSeqDom j) ((F.extend 1).toConfig.cast D.size_eq_N0) ⟨(j, z, μ), hcL⟩ := by
      refine Eq.trans ?_ (congrArg (fun g : GLN ↦ expU (Complex.I • B μ (crd D.toSeqDom j z)) * g) hold.symm)
      exact (oldData_of_not_lt _ _ _ (lt_irrefl j)).trans
        (congrArg (fun g : GLN ↦ expU (Complex.I • B μ (crd D.toSeqDom j z)) * g) (oldData_of_not_lt _ _ _ (lt_irrefl j)).symm)
    have h2 : crd D.toSeqDom j z = y.cast (D.cellNum_eq_nn hj) :=
      (Site.cast_cast_symm (D.cellNum_eq_nn hj) (crd D.toSeqDom j z)).symm.trans (congrArg (Site.cast (D.cellNum_eq_nn hj)) hy)
    rw [h1, hy]
    refine (congrArg₂ (· * ·) (congrArg (fun w ↦ expU (Complex.I • B μ w)) h2) hav).trans (heq hj _ hb hb₁ hb₂).symm

end DomainSeq

end WilsonLoop

end CoreLean

end
