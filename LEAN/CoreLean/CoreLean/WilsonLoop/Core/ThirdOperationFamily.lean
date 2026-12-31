module

public import CoreLean.WilsonLoop.Core.CentreOuterRadii
public import CoreLean.WilsonLoop.Core.ExplicitFamilyOpen
public import CoreLean.WilsonLoop.Core.ReadsOldFamily
public import CoreLean.WilsonLoop.Core.TermPieceFamily
public import CoreLean.WilsonLoop.Core.TermReadsFamily
public import CoreLean.WilsonLoop.Core.InnerNumbers

/-!
# The pieces of a term along the third configuration of an operation

Core, `def:term-pieces`(iii), `prop:chain-membership`(iii): a holomorphic family over one critical gauge field, whose transform is the third configuration on the reading set, gives the family of the pieces.

* `StepFrame.exists_open_readsOldTerms`: the terms read all members near the segment, if the family uses a part `σ < 1` of the room.
* `StepFrame.isPieceFamily_of_reads`: the family of the pieces from the family of the third configuration, its transformation, and the rotation and the boundary fields of the argument.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label ParamExp Label.TermPieceChain Lattices SeqDom PairConcrete SequenceAverages RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **The terms read all members near the segment** (Core, `prop:chain-membership`(iii)): the hypotheses are those of `StepFrame.readsOldTerms_of_family`, but the explicit conditions and the Hölder bound use only the part `σ < 1` of
the room, so that they hold with the whole room near the segment. The members `R e z` depend on a parameter `e` as well, and the conditions are known at `e₀` only. A member `R e (a + ib)` is joined to the real members by the family
`ζ ↦ R e (a + bζ)`. -/
theorem StepFrame.exists_open_readsOldTerms {Φ : StepFrame C G} (hΦ : Φ.HasClass) (hn : StepPairNums Φ) (hL : 28 ≤ C.L) {t : CoreTerm C G n} (hk : n ≤ Φ.D₀.toSeqDom.k) {Y₁ : Finset (Site C.size)} {Ω : ℕ → Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
    (hΩ : ∀ l, Ω l = C.toScales.toTorus (t.label.Ω l)) {Y : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))} (hY : Y = C.toScales.toTorus (Y₁ ∩ t.label.support)) {U : Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)}
    (hU : selfRoot Φ.c.hG Φ.D₀.toSeqDom n Ω Y U ∈ criticalRoots Φ.c.hG Φ.D₀.toSeqDom Φ.αr Φ.bases)
    (hUl : IsLayerRegular Φ.c.hG Φ.D₀.toSeqDom Φ.ρ.Kreg (fun i ↦ Φ.ρ.factor .large n i * Φ.ρ.reg i) (selfRoot Φ.c.hG Φ.D₀.toSeqDom n Ω Y U).P)
    (hreg : IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr n Ω (WalkFamilies.latSupport Φ.D₀.toSeqDom (Site.cast Φ.D₀.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) U)
    -- the family over `U` at the parameter `e₀`
    {W : ℂ → Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)} {F : ℂ → BaseForms N Φ.D₀.toSeqDom} {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ < 1) (hβ : 0 < Φ.ρ.β) (hρ : ∀ i ≤ n, 0 < Φ.ρ.ρ₀ i ∧ 0 < Φ.ρ.ρ₁ i)
    (hF : ∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := Φ.D₀.toSeqDom) Y F (y * Complex.I)) (hreal : ∀ᶠ r : ℝ in 𝓝 0, FormsReal (S := Φ.D₀.toSeqDom) G Y (F r))
    (hE : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions Φ.D₀.toSeqDom G Φ.Q₀.βd Ω n Y ((Φ.ρ.narrow σ).factor .large n) (Φ.ρ.narrow σ).ρ₀ (Φ.ρ.narrow σ).ρ₁ Φ.ρ.CJ (W (y * Complex.I))
      (current (aC Φ.D₀.toSeqDom) Φ.c.hG (W (y * Complex.I))) U (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p)
    (hH : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound Φ.D₀.toSeqDom ((1 + Φ.Q₀.βd) / 2) Ω n Y (fun i ↦ (Φ.ρ.narrow σ).factor .large n i * (Φ.ρ.narrow σ).ρ₁ i) U (F (y * Complex.I)).A)
    -- the members
    {E : Type*} [TopologicalSpace E] {e₀ : E} {R : E → ℂ → Config N C.size} (hRW : ∀ y ∈ Set.Icc (-1 : ℝ) 1, EqOnBondsIn (Y₁ ∩ t.label.support) ((W (y * Complex.I)).cast Φ.D₀.size_eq_N0.symm) (R e₀ (y * Complex.I)))
    (hRc : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, ContinuousAt (fun q : E × ℂ ↦ (R q.1 q.2 μ x : Matrix (Fin N) (Fin N) ℂ)) (e₀, y * Complex.I))
    (hRa : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ q : E × ℂ in 𝓝 (e₀, (y : ℂ) * Complex.I), ∀ μ x, AnalyticAt ℂ (fun z ↦ (R q.1 z μ x : Matrix (Fin N) (Fin N) ℂ)) q.2 ∧ R q.1 q.2 μ x ∈ G.complexified)
    (hRr : ∀ᶠ q : E × ℝ in 𝓝 (e₀, 0), ∀ μ x, R q.1 q.2 μ x ∈ G.carrier) (hRb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ q : E × ℂ in 𝓝 (e₀, (y : ℂ) * Complex.I), Φ.bases.holds n Ω Y U ((R q.1 q.2).cast Φ.D₀.size_eq_N0)) :
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ q : E × ℂ in 𝓝 (e₀, (y : ℂ) * Complex.I), Φ.ReadsOldTerms t hk Y₁ (R q.1 q.2) ∧ ∀ {j : ℕ}, j ≤ n → ∀ {X : Finset (Site C.size)}, X ⊆ Y₁ →
      ∃ P : PairData Φ.D₀.toSeqDom N, Φ.ReadsPairData t.label (readSize n j) ∅ j X (R q.1 q.2) P ∧ P.U = U := by
  have hv : Φ.ρ.IsValid N Φ.D₀.toSeqDom.L := hΦ.valid
  have hvσ : (Φ.ρ.narrow σ).IsValid N Φ.D₀.toSeqDom.L := hv.narrow hβ hσ hσ₁.le
  have hL' : 28 ≤ Φ.D₀.toSeqDom.L := hL
  have hCJ : 0 < Φ.ρ.CJ := zero_lt_one.trans_le hv.one_le_CJ
  have h0 : Ω 0 = Set.univ := (hΩ 0).trans t.label.toDomainSeq.toSeqDom.Ω_zero
  have hroom (i : ℕ) (hi : i ≤ n) {r : ℝ} (hr : 0 < r) : (Φ.ρ.narrow σ).factor .large n i * (Φ.ρ.narrowScale σ * r) < Φ.ρ.factor .large n i * r := by
    rw [hv.narrow_large hβ hσ hσ₁.le n i r]
    exact sub_lt_self _ (mul_pos (mul_pos (mul_pos (sub_pos.2 hσ₁) (hv.room_pos hβ)) (pow_pos (by norm_num) _)) hr)
  have hsm (i : ℕ) (hi : i ≤ n) : (Φ.ρ.narrow σ).factor .large n i * (Φ.ρ.narrow σ).ρ₁ i ≤ 1 / 1024 := by
    have h₁ : (Φ.D₀.toSeqDom.L : ℝ) ^ 2 * ((Φ.ρ.narrow σ).ρ₀ i + (Φ.ρ.narrow σ).ρ₁ i) ≤ 1 / (512 * Real.sqrt N) := hvσ.small i
    have h₂ : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
    have h₃ : (28 : ℝ) ≤ Φ.D₀.toSeqDom.L := by exact_mod_cast hL'
    have h₄ : (2 : ℝ) ≤ (Φ.D₀.toSeqDom.L : ℝ) ^ 2 := (by norm_num : (2 : ℝ) ≤ 28 ^ 2).trans (pow_le_pow_left₀ (by norm_num) h₃ 2)
    have h₅ : 1 / (512 * Real.sqrt N) ≤ 1 / 512 := one_div_le_one_div_of_le (by norm_num) (by linarith only [h₂])
    have h₆ := hvσ.ρ₀_nonneg i
    have h₇ := hvσ.ρ₁_nonneg i
    have h₈ := mul_le_mul_of_nonneg_right h₄ (add_nonneg h₆ h₇)
    have h₉ := mul_le_of_le_one_left h₇ (hvσ.factor_mem (S := Φ.D₀.toSeqDom) .large hi).2
    linarith only [h₁, h₅, h₆, h₈, h₉]
  have hN : 4 * Φ.D₀.toSeqDom.L ^ n < SequenceAverages.N0 Φ.D₀.toSeqDom := by
    rw [← Φ.D₀.size_eq_N0]
    exact C.four_mul_pow_lt_size t.label.ord_le
  have hbond (μ : Fin 4) (x : Site (SequenceAverages.N0 Φ.D₀.toSeqDom)) (hx : x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet Φ.D₀.toSeqDom Y) μ) : (μ, x.cast Φ.D₀.size_eq_N0.symm) ∈ bondsIn (Y₁ ∩ t.label.support) := by
    refine (cast_mem_bondsOf_fineSet_iff (S' := Φ.D₀.toSeqDom) (h := Φ.D₀.size_eq_N0) (X' := Y) (by rw [hY]; exact Φ.D₀.ef_preimage_toTorus (Y₁ ∩ t.label.support))).1 ?_
    rwa [Site.cast_cast_symm]
  have hcV (R' : Config N C.size) (μ : Fin 4) (x : Site (SequenceAverages.N0 Φ.D₀.toSeqDom)) : R'.cast Φ.D₀.size_eq_N0 μ x = R' μ (x.cast Φ.D₀.size_eq_N0.symm) := by
    have h := Config.cast_apply_cast Φ.D₀.size_eq_N0 R' μ (x.cast Φ.D₀.size_eq_N0.symm)
    rwa [Site.cast_cast_symm] at h
  obtain ⟨V, hV⟩ : ∃ V : E → ℂ → Config N (SequenceAverages.N0 Φ.D₀.toSeqDom), ∀ e z, V e z = (R e z).cast Φ.D₀.size_eq_N0 := ⟨_, fun _ _ ↦ rfl⟩
  have hfam := ExplicitConditions.exists_open_family (G := G) (S := Φ.D₀.toSeqDom) (Ω := Ω) (j := n) (X := Y) Φ.c.hG (βd := Φ.Q₀.βd) (CJ := Φ.ρ.CJ) (β := (1 + Φ.Q₀.βd) / 2) hCJ (d' := (Φ.ρ.narrow σ).factor .large n) (ρ₀' := (Φ.ρ.narrow σ).ρ₀)
    (ρ₁' := (Φ.ρ.narrow σ).ρ₁) (d := Φ.ρ.factor .large n) (ρ₀ := Φ.ρ.ρ₀) (ρ₁ := Φ.ρ.ρ₁) (fun i hi ↦ hroom i hi (hρ i hi).1) (fun i hi ↦ hroom i hi (hρ i hi).2) hsm h0 hN (W := W) (F := F) (U := U) hF hreal hE hH (E := E) (e₀ := e₀) (V := V)
    (fun y hy μ x hx ↦ by
      have h := hRW y hy (μ, x.cast Φ.D₀.size_eq_N0.symm) (hbond μ x hx)
      have h' := Config.cast_apply_cast Φ.D₀.size_eq_N0.symm (W (y * Complex.I)) μ x
      rw [hV, hcV]
      exact h'.symm.trans h)
    (fun y hy μ x ↦ by simp only [hV, hcV]; exact hRc y hy μ _)
    (fun y hy ↦ (hRa y hy).mono fun q hq μ x ↦ by simp only [hV, hcV]; exact hq μ _)
    (hRr.mono fun q hq μ x ↦ by rw [hV, hcV]; exact hq μ _)
  intro y hy
  have hbase := eventually_along_segment (E := E) (e₀ := e₀) (P := fun e z ↦ Φ.bases.holds n Ω Y U ((R e z).cast Φ.D₀.size_eq_N0)) hRb y hy
  filter_upwards [hfam y hy, hbase] with q ⟨W₁, F₁, k₁, k₂, k₃, k₄, k₅, k₆⟩ hb
  refine Φ.readsOldTerms_of_family hΦ hn hL hk hΩ hY hU hUl hreg (W := W₁) (F := F₁) k₂ k₃ k₄ k₅ k₆ (fun y' hy' ↦ ?_) fun b _ ↦ ?_
  · rw [k₁, hV]
    exact hb y' hy'
  · rw [k₁, hV, Complex.re_add_im]
    exact Config.cast_apply_cast Φ.D₀.size_eq_N0 (R q.1 q.2) b.1 b.2

/-- **The family of the pieces from the family of the third configuration** (Core, `def:term-pieces`(iii), `prop:chain-membership`(iii)): the members are read in the gauge `w`, and the rotation and the boundary fields of the argument
are transformed with them. -/
theorem StepFrame.isPieceFamily_of_reads {Φ : StepFrame C G} (hΦ : Φ.HasClass) (hnum : StepPairNums Φ) {t : CoreTerm C G (n + 1)} {hn : n + 1 ≤ Φ.D₀.toSeqDom.k} (hθ : ∀ m, 0 ≤ Φ.θmv m) (hR24 : ∀ i ≤ n + 1, 24 ≤ C.R i)
    (hRM : 3 * (C.L : ℝ) ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ)) {Dc : DensityCouplings N C} (ht : t.IsDensityTerm Φ.c Dc Φ.Sp)
    (hold : t.IsDefinedOnMoves Φ.c Φ.D₀ hn Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr (Φ.fluct t.formation)) (hlast : t.IsDefinedLast Φ.c Φ.D₀ hn Φ.Q₀ Φ.ρ Φ.roots Φ.τr (Φ.fluct t.formation))
    (hrel : ∀ q ∈ t.label.relics, q.1 ≤ n) (hRd : ∀ j : Fin (n + 1), (t.rFamily j).IsDefinedOnDeep Φ.D₀ Φ.Q₀ Φ.ρ Φ.roots (readSize (n + 1) (j + 1)))
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi (n + 1) t.label.ord_le).Idx)} {A : TermPieceChain t.label G P 𝒳} {b : A.PieceReading} {v : ℂ → A.TermPiecePoint} (hb : ∀ x : ℝ, b.member x = v x)
    {F : ScaleForms N C.size} (hF : (fun l ↦ Form1.cast Φ.D₀.size_eq_N0 (F l)) ∈ Φ.fluct t.formation) (hFG : ∀ l μ x, F l μ x ∈ G.lie) (p : t.Pending) {D : t.label.ChainDomains} {s : Fin 3 → (C.pi (n + 1) t.label.ord_le).Idx → ℂ}
    -- the third configuration on all bonds
    (hc : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z ↦ ((v z).pieceThird D (pieceParameterLine s z) μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hcG : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ x, (v z).pieceThird D (pieceParameterLine s z) μ x ∈ G.complexified)
    (hcr : ∀ᶠ x : ℝ in 𝓝 0, ∀ μ y, (v x).pieceThird D (pieceParameterLine s x) μ y ∈ G.carrier)
    -- the transformation of the reading, the rotation, and the boundary fields
    {w r₀ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : ℂ → ScaleForms N C.size} {h₀ : ℝ → Config N C.size → ScaleForms N C.size}
    (hw : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x, AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ (r₀ z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hwG : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ x, w z x ∈ G.complexified ∧ r₀ z x ∈ G.complexified)
    (hwr : ∀ᶠ x : ℝ in 𝓝 0, ∀ y, w x y ∈ G.carrier ∧ r₀ x y ∈ G.carrier) (hh : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i μ x, AnalyticAt ℂ (fun z ↦ h z i μ x) (y * Complex.I))
    (hh₀ : ∀ i, n + 1 < i → ∀ z μ x, h z i μ x = 0)
    (hhr : ∀ᶠ x : ℝ in 𝓝 0, (∀ i μ y, h x i μ y ∈ G.lie) ∧ ∀ i μ y, (μ, y) ∈ t.readBonds A.readSites i → h x i μ y = Ad (w x y) (h₀ x ((v x).pieceThird D (pieceParameterLine s x)) i μ y))
    (hrot : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ j : Fin (n + 1), ∀ X ∈ t.label.boundaryDomains j, (t.bFamily j).support X ⊆ A.readSites → Φ.IsReadRotation t j X (w z * r₀ z) fun i ↦ h z (i + 1))
    -- the terms read the members near the segment
    {U : Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)} {S : Set ℂ} (hS : IsOpen S) (hseg : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (y : ℂ) * Complex.I ∈ S)
    (hread : ∀ z ∈ S, Φ.ReadsOldTerms t hn A.readSites (((v z).pieceThird D (pieceParameterLine s z)).gauge (w z)) ∧ ∀ {j : ℕ}, j ≤ n + 1 → ∀ {X : Finset (Site C.size)}, X ⊆ A.readSites →
      ∃ Q : PairData Φ.D₀.toSeqDom N, Φ.ReadsPairData t.label (readSize (n + 1) j) ∅ j X (((v z).pieceThird D (pieceParameterLine s z)).gauge (w z)) Q ∧ Q.U = U)
    -- the reading at the point itself
    (hI : pieceParameterLine s Complex.I = s) (hbg : (b.read D s).gauge ((v Complex.I).pieceThird D s) = w Complex.I) (hbr : (b.read D s).inputRotation = r₀ Complex.I) (hbh : (b.read D s).boundary ((v Complex.I).pieceThird D s) = h Complex.I) :
    Φ.IsPieceFamily t (v Complex.I) b F p A.readSites (fun x ↦ r₀ x) h₀ D s := by
  -- one open set around the segment
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → Prop, Q = fun z ↦ z ∈ S ∧
      (∀ μ x, AnalyticAt ℂ (fun z ↦ ((v z).pieceThird D (pieceParameterLine s z) μ x : Matrix (Fin N) (Fin N) ℂ)) z) ∧ (∀ μ x, (v z).pieceThird D (pieceParameterLine s z) μ x ∈ G.complexified) ∧
      (∀ x, AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) z ∧ AnalyticAt ℂ (fun z ↦ (r₀ z x : Matrix (Fin N) (Fin N) ℂ)) z) ∧ (∀ x, w z x ∈ G.complexified ∧ r₀ z x ∈ G.complexified) ∧
      (∀ i ∈ Finset.range (n + 2), ∀ μ x, AnalyticAt ℂ (fun z ↦ h z i μ x) z) ∧
      ∀ j : Fin (n + 1), ∀ X ∈ t.label.boundaryDomains j, (t.bFamily j).support X ⊆ A.readSites → Φ.IsReadRotation t j X (w z * r₀ z) fun i ↦ h z (i + 1) := ⟨_, rfl⟩
  have hnear (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), Q z := by
    rw [hQ]
    refine (hS.eventually_mem (hseg y hy)).and ((eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ (hc y hy μ x).eventually_analyticAt).and ((hcG y hy).and
      ((eventually_all.2 fun x ↦ (hw y hy x).1.eventually_analyticAt.and (hw y hy x).2.eventually_analyticAt).and ((hwG y hy).and
        (((Finset.eventually_all _).2 fun i _ ↦ eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ (hh y hy i μ x).eventually_analyticAt).and (hrot y hy))))))
  have hmem (z : ℂ) (hz : z ∈ interior {z | Q z}) : Q z := interior_subset hz
  have hin (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : (y : ℂ) * Complex.I ∈ interior {z | Q z} := mem_interior_iff_mem_nhds.2 (hnear y hy)
  have hinv {f : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {z : ℂ} {x : Site C.size} (hf : AnalyticAt ℂ (fun z ↦ (f z x : Matrix (Fin N) (Fin N) ℂ)) z) :
      AnalyticAt ℂ (fun z ↦ (((f z)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) z := hf.val_units_inv
  refine ⟨interior {z | Q z}, fun z ↦ ((v z).pieceThird D (pieceParameterLine s z)).gauge (w z), fun z ↦ w z * r₀ z, h, isOpen_interior, hin, ?_, ?_, ?_, hbh.symm, ?_⟩
  · refine readsAlong_of_reads (Φ := Φ) (t := t) (hn := hn) (Dc := Dc) (Y₁ := A.readSites) (S := interior {z | Q z}) (U₀ := U) (r := fun z ↦ w z * r₀ z) (h := h)
      hΦ hnum hθ hR24 hRM ht hold hlast hrel hRd (fun μ x z hz ↦ ?_) (fun z hz μ x ↦ ?_) (fun x z hz ↦ ?_) (fun z hz x ↦ ?_) (fun i μ x z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) hF hFG p
    all_goals have hz' := hmem z hz; rw [hQ] at hz'; obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ := hz'
    · have e (z : ℂ) : ((((v z).pieceThird D (pieceParameterLine s z)).gauge (w z) μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
          (w z x : Matrix (Fin N) (Fin N) ℂ) * ((v z).pieceThird D (pieceParameterLine s z) μ x : Matrix (Fin N) (Fin N) ℂ) * ((w z)⁻¹ (x + unit _ μ) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
        rw [Config.gauge, Pi.inv_apply, Units.val_mul, Units.val_mul]
      simp only [e]
      exact ((q₄ x).1.mul (q₂ μ x)).mul (hinv (q₄ _).1)
    · exact mul_mem (mul_mem (q₅ x).1 (q₃ μ x)) (inv_mem (q₅ _).1)
    · simp only [Pi.mul_apply, Units.val_mul]
      exact (q₄ x).1.mul (q₄ x).2
    · exact mul_mem (q₅ x).1 (q₅ x).2
    · by_cases hi : i ∈ Finset.range (n + 2)
      · exact q₆ i hi μ x
      · simp only [hh₀ i (by rw [Finset.mem_range] at hi; omega)]
        exact analyticAt_const
    · exact (hread z q₁).1
    · intro j hj X hX
      exact (hread z q₁).2 (j := j) hj (X := X) hX
    · exact q₇
  · change ((v Complex.I).pieceThird D (pieceParameterLine s Complex.I)).gauge (w Complex.I) = ((v Complex.I).pieceThird D s).gauge ((b.read D s).gauge ((v Complex.I).pieceThird D s))
    rw [hI, hbg]
  · rw [hbg, hbr]
  · filter_upwards [hcr, hwr, hhr] with x h₁ h₂ h₃
    rw [hb x]
    exact ⟨h₁, fun y ↦ (h₂ y).2, h₃.1, w x, fun y ↦ (h₂ y).1, rfl, rfl, h₃.2⟩

end CoreLean.WilsonLoop

end
