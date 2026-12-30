module

public import CoreLean.WilsonLoop.Core.PlainChainReading
public import CoreLean.WilsonLoop.Core.PlainChainRecursion
public import CoreLean.WilsonLoop.Core.ArgumentGaugeBoundary
public import CoreLean.WilsonLoop.Core.StepDensityTerms
public import CoreLean.WilsonLoop.Core.DeterminingSetBridge
public import CoreLean.WilsonLoop.Core.RelicLayer
public import CoreLean.WilsonLoop.Core.TermPieceChain

/-!
# The comparison disc of the relic term in a piece

Core, `def:term-pieces`(iii) and `lem:kept-pieces`. Read the relic term on the
support of the label, using the same family class for the disc and the variation.
The plain endpoint is independent of the three expansion parameters.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages PairConcrete RetainedSmallField WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n}

/-- The two logarithms and the rotation of `eq:kept-rotation` transported to
the plain frame. A boundary bond of index `i + 1` reads the averages at `i`.
Only the bonds of `Sd` enter the logarithm of the quotient. -/
def Label.keptPieceChange (ℓ : Label C n) (m : ℕ)
    (U V V' : Config N C.size) (k w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (g : Site (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (h : Fin m → Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom))
    (Sd : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom))) :
    KeptChange N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom) m := by
  classical
  let e := ℓ.toDomainSeq.size_eq_N0
  let u := blockChainTransport ℓ.toDomainSeq.toSeqDom (U.cast e)
  exact {
    L := fun x ↦ Ad (k (x.cast e.symm))⁻¹ ((-Complex.I) • Average.logU (w (x.cast e.symm)))
    B := fun i μ x ↦ if (μ, x) ∈ Sd (i + 1) then
      if hi : (i : ℕ) ≤ C.k then
        Ad (k (x.cast e.symm))⁻¹ (bondRows (C.complexAverages V' i) (C.complexAverages V i)
          (μ, (C.cells i hi).cubeOf (x.cast e.symm)))
      else 0
      else 0
    r := fun x ↦ (k (x.cast e.symm))⁻¹ * u x
    g := g
    h := h }

/-- At a relic anchor the argument transport is the identity, so that the
three bounds needed are those of the plain frame, the comparison gauge and
the input rotation (Core, `lem:anchor-reaction`, `eq:kept-rotation`). -/
theorem Label.Formation.keptPiece_anchor {ℓ : Label C n} (f : ℓ.Formation)
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics) (hm : r.1 < n)
    {y : Site C.size} (hy : y ∈ C.relicAnchors r)
    {U V V' : Config N C.size} {k w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {g : Site (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {h : Fin r.1 → Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom)}
    {Sd : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom))}
    {Z θ : ℝ} (hZ : 1 ≤ Z) (ht : θ ∈ Set.Icc (0 : ℝ) 1)
    (hk : AnchorBound (k y) (1 / 32 * θ * 2⁻¹ ^ (n - r.1)))
    (hw : Z * ‖(w y).val - 1‖ ≤ θ / 256)
    (hg : AnchorBound (g (y.cast ℓ.toDomainSeq.size_eq_N0)) (7 / 8 * θ * 2⁻¹ ^ (n - r.1))) :
    (ℓ.keptPieceChange r.1 U V V' k w g h Sd).AtAnchor (y.cast ℓ.toDomainSeq.size_eq_N0) Z θ := by
  have hfix : blockChainTransport ℓ.toDomainSeq.toSeqDom (U.cast ℓ.toDomainSeq.size_eq_N0)
      (y.cast ℓ.toDomainSeq.size_eq_N0) = 1 := by
    have hmem := f.anchor_layer hr hy
    have hy' := hy
    rw [CubeSystem.relicAnchors, dite_eq_left (ℓ.relic_scale_le_k hr)] at hy'
    obtain ⟨b, rfl⟩ := (Finset.mem_filter.mp hy').2.1
    exact (ℓ.toDomainSeq.fixesDetermining_iff _).mp (blockChainTransport_fixes _ _)
      _ (ℓ.relic_scale_le_k hr) b ((ℓ.toDomainSeq.mem_layer).mpr (Finset.mem_sdiff.mpr hmem))
  have hage : (2⁻¹ : ℝ) ^ (n - r.1) ≤ 1 / 2 := by
    simpa only [pow_one, one_div] using pow_le_pow_of_le_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (by omega : 1 ≤ n - r.1)
  have hk' : AnchorBound (k y) (θ / 32) := AnchorBound.mono
    (by linarith only [mul_le_mul_of_nonneg_left hage ht.1, ht.1]) hk
  have hω : ‖(w y).val - 1‖ ≤ 1 / 2 :=
    (le_mul_of_one_le_left (norm_nonneg _) hZ).trans (hw.trans (by linarith only [ht.2]))
  refine ⟨ht.1, ht.2, ?_, ?_, AnchorBound.mono
    (by linarith only [mul_le_mul_of_nonneg_left hage ht.1]) hg⟩
  · simp only [keptPieceChange, Site.cast_symm_cast]
    have had := (norm_Ad_le_two_of_near (hk'.1.trans (by linarith only [ht.2]))
      ((-Complex.I) • Average.logU (w y))).2
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, Average.logU] at had
    rw [Average.logU]
    linarith only [hw, mul_le_mul_of_nonneg_left had (zero_le_one.trans hZ),
      mul_le_mul_of_nonneg_left (RegularAverages.norm_LogM_le hω) (zero_le_one.trans hZ)]
  · simp only [keptPieceChange, Site.cast_symm_cast, hfix, mul_one]
    exact hk'.inv

omit [NeZero N] in
/-- Exponentiating the logarithm after changing frame. -/
theorem keptLog_exp (k v : (Matrix (Fin N) (Fin N) ℂ)ˣ) (hv : ‖v.val - 1‖ < 1) :
    expU (Complex.I • Ad k⁻¹ ((-Complex.I) • Average.logU v)) = k⁻¹ * v * k := by
  have he : expU (Complex.I • (-Complex.I) • Average.logU v) = v := by
    refine Units.ext ?_
    rw [expU_val, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, Average.logU,
      exp_LogM hv]
  rw [← Ad_smul, ← expU_conj, inv_inv, he]

omit [NeZero N] [CompactSpace G.carrier] in
/-- The two endpoint identities on each boundary bond, with the actual
quotient of the two third configurations (Core, `eq:read-boundary-field`). -/
theorem Label.keptPieceChange_one {ℓ : Label C n} {m : ℕ} (hm : m ≤ C.k)
    {U V V' : Config N C.size} {k w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {g : Site (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {h : Fin m → Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom)}
    {Sd : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom))}
    {Z : ℝ} {rb : BoundaryRadii} {Ω : ℕ → Finset (Site (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom))}
    {Y : Finset (Site (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom))}
    (hZ : 1 ≤ Z) (hs : (ℓ.keptPieceChange m U V V' k w g h Sd).IsSmall G Z rb Ω Y Sd)
    (i : Fin m) (μ : Fin 4) (y : Site C.size) (hw : ‖(w y).val - 1‖ < 1) :
    let x := y.cast ℓ.toDomainSeq.size_eq_N0
    let z := (C.cells i (i.isLt.le.trans hm)).cubeOf y
    let Q := C.complexAverages V' i μ z * (C.complexAverages V i μ z)⁻¹
    let u := blockChainTransport ℓ.toDomainSeq.toSeqDom (U.cast ℓ.toDomainSeq.size_eq_N0) x
    let d := ℓ.keptPieceChange m U V V' k w g h Sd
    (μ, x) ∈ Sd (i + 1) → ‖Q.val - 1‖ < 1 →
      d.rotation 1 x = (w y * k y)⁻¹ * u * g x ∧
      expU (Complex.I • d.field 1 i μ x) =
        (w y * k y)⁻¹ * (Q * expU (Complex.I • Ad u (h i μ x))) * (w y * k y) := by
  intro x z Q u d hx hQ
  refine hs.one hZ i μ x (k := k y) (u := u) (ω := w y) (Q := Q) ?_ ?_ ?_
  · simp only [keptPieceChange, x, Site.cast_symm_cast]
    rfl
  · simp only [keptPieceChange, x, Site.cast_symm_cast]
    exact keptLog_exp _ _ hw
  · have hi : (i : ℕ) ≤ C.k := i.isLt.le.trans hm
    simp only [keptPieceChange, ite_eq_left hx, dite_eq_left hi]
    unfold x
    rw [Site.cast_symm_cast]
    exact keptLog_exp (k y) Q hQ

/-- **The hypothesis of `BoundaryFamily.VariesBy.norm_keptPiece_le` for a kept relic**.
The plain pair is supplied as the joined parent of a move at the scale of the
relic. The comparison concerns the stars read by the term. The field bound
includes the Hölder number of the first differences. -/
theorem StepFrame.IsStepTerm.keptPieceDisc {Φ : StepFrame C G}
    {hn : n ≤ Φ.D₀.toSeqDom.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}
    {Dc : DensityCouplings N C} (ht : Φ.IsStepTerm hn Rf Dc t)
    (r : {r // r ∈ t.label.relics}) (hm : r.1.1 < n)
    {F : ScaleForms N (SequenceAverages.N0 Φ.D₀.toSeqDom)}
    (hF : F ∈ Φ.fluct t.formation) (hFl : ∀ l μ x, F l μ x ∈ G.lie) (p : t.Pending) :
    let D := t.label.toDomainSeq
    let j := t.label.ord_le
    let Ωb := t.ownLayers D j (.inr r)
    let X := t.oldSupport D j (.inr r) ∩ t.label.support
    ∃ lam : ℝ, (lam = 7 / 8 ∨ lam = 1) ∧
    let o := t.oldTerm Φ.c D j lam Ωb (.inr r)
    let Y := o.B.support o.X
    let rb : BoundaryRadii := ⟨Φ.c.rotationRadius, lam, Φ.c.boundaryFieldRadius⟩
    let Sd := o.geo.boundaryBondsIn o.Sd Y
    let 𝒜 := {φ : PolydiscFamily (BdArgs N (SequenceAverages.N0 D.toSeqDom) r.1.1 Y) |
      (φ.map (pullArgs D.size_eq_N0 fun x hx ↦
        (((t.relicTerm r.1 r.2).term.cut t.label.support).castGrid_support D.size_eq_N0
          (FinerIdx.grid (S := D.toSeqDom) j (t.action.relicIdx t.label D j r).1) rfl
          (TermAction.sameCubes_grid D j (t.action.relicIdx t.label D j r)) x).2 hx)).map
          (BdArgs.cut (X := (t.relicTerm r.1 r.2).term.support {(t.relicTerm r.1 r.2).cube})) ∈
        Φ.Sp.relicFamiliesIn r.1.1 t.label.support
          ((t.relicTerm r.1 r.2).term.support {(t.relicTerm r.1 r.2).cube})}
    o.B.VariesBy o.X 𝒜 (Φ.c.B₀ * Φ.Sp.relicNumber r.1) ∧
    ∀ {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n j).Idx)}
      {A : t.label.TermPieceChain G P 𝒳} (u : A.TermPiecePoint)
      (J : t.label.ChainDomains) (Zp : t.label.ChainCentre G)
      (W : Config N C.size) (k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (g : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (h : Fin r.1.1 → Form1 N (SequenceAverages.N0 D.toSeqDom))
      (P₀ : PairData Φ.D₀.toSeqDom N) (Z ts b : ℝ),
    P₀.Ub = W.cast D.size_eq_N0 → P₀.J = current (aC Φ.D₀.toSeqDom) Φ.c.hG P₀.Ub →
    1 < Z → 0 < ts → 8 * (ts * (1 / 2)) ≤ Φ.θmv r.1.1 * 4⁻¹ ^ (n - r.1.1) →
    Z * b ≤ ts / 2 * (1 / 2) →
    MovePair Φ.Q₀ Φ.ρ Φ.roots P₀ r.1.1 r.1.1 D.toSeqDom.Ω (C.toTorus X) (C.toTorus X) ts (1 / 2) →
    IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr r.1.1 D.toSeqDom.Ω
      (t.marginZone D j (.inr r)) P₀.U →
    let V := A.h𝒳.plainThird A.hL A.𝔫.toBoundaryParams J Zp u.F.pairConfig
    let plain := o.B o.X (PairOn.ofCurrent (aC D.toSeqDom) Φ.c.hG Y (W.cast D.size_eq_N0))
      F p ((fun x ↦ (k (x.cast D.size_eq_N0.symm))⁻¹ *
        blockChainTransport D.toSeqDom (u.F.pairConfig.cast D.size_eq_N0) x) * g)
      (fun i μ x ↦ Ad ((k (x.cast D.size_eq_N0.symm))⁻¹ *
        blockChainTransport D.toSeqDom (u.F.pairConfig.cast D.size_eq_N0) x) (h i μ x))
    ∀ {E : Finset (Site C.size)}, X ⊆ E → EqOnBondsIn E V (W.gauge k) →
      (∀ x, k x ∈ G.complexified) → (∀ x ∈ E, ∀ B, ‖Ad (k x)⁻¹ B‖ ≤ 16 * ‖B‖) →
    ∀ (s : Fin 3 → (C.pi n j).Idx → ℂ) {H : Form1 N C.size}
      {w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {a : Site C.size → ℝ},
    let V' := u.pieceThird J s
    let d := t.label.keptPieceChange r.1.1 u.F.pairConfig V V' k w g h Sd
    (t.label.labelSeqOn A.𝔫.toBoundaryParams J.Y₁).IsSmoothLayerMove G E V a H w V' →
    FieldBounds Φ.D₀.toSeqDom (C.toTorus X) r.1.1 P₀.U Φ.Q₀.βd b
      (Form1.cast D.size_eq_N0 (AdF1 (fun x ↦ (k x)⁻¹) H)) →
    d.IsSmall G Z rb Ωb Y Sd →
    (∀ x ∈ C.relicAnchors r.1, x ∈ t.label.support →
      let θ := C.anchorConst * Φ.c.collection.ρ₂ r.1.1
      θ ∈ Set.Icc (0 : ℝ) 1 ∧ AnchorBound (k x) (1 / 32 * θ * 2⁻¹ ^ (n - r.1.1)) ∧
      Z * ‖(w x).val - 1‖ ≤ θ / 256 ∧
      AnchorBound (g (x.cast D.size_eq_N0)) (7 / 8 * θ * 2⁻¹ ^ (n - r.1.1))) →
    o.B.KeptDisc o.X 𝒜 F p Z plain
      (o.B o.X (PairOn.ofCurrent (aC D.toSeqDom) Φ.c.hG Y
        ((V'.gauge (w * k)⁻¹).cast D.size_eq_N0)) F p (d.rotation 1) (d.field 1)) := by
  intro D j Ωb X
  obtain ⟨lam, hl, hdef⟩ := ht.defined (.inr r) (Finset.inr_mem_disjSum.2 (Finset.mem_attach _ _))
  refine ⟨lam, hl, ?_⟩
  intro o Y rb Sd 𝒜
  refine ⟨ht.isTerm.oldTerm_variesBy (D := D) (hn := j) lam Ωb r, ?_⟩
  intro P 𝒳 A u J Zp W k g h P₀ Z ts b hW hJ hZ hts ha hb M hreg V plain E hX hv hk hAd
    s H w a V' d hmove hB hs hanc
  let H' := Form1.cast D.size_eq_N0 (AdF1 (fun x ↦ (k x)⁻¹) H)
  have hH : ∀ μ x, H' μ x ∈ G.lieC := by
    intro μ x
    unfold H'
    rw [Form1.cast_apply_eq]
    exact GaugeGroup.Ad_mem_lieC Φ.c.hG (G.complexified.inv_mem (hk _)) (hmove.mem_lieC _ _)
  have hdef' : t.IsDefinedAt Φ.c D j Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr
      (Φ.fluct t.formation) (.inr r) lam := hdef.of_seq
  have hac : ∀ x ∈ C.relicAnchors r.1, x ∈ t.label.support →
      d.AtAnchor (x.cast D.size_eq_N0) Z (C.anchorConst * Φ.c.collection.ρ₂ r.1.1) := by
    intro x hx hxW
    obtain ⟨hθ, hk', hw, hg⟩ := hanc x hx hxW
    exact t.formation.keptPiece_anchor r.2 hm hx hZ.le hθ hk' hw hg
  have hdisc := CoreTerm.keptDisc_of_plainComparison (D₀ := Φ.D₀) (P := P₀) r hm
    (fun _ _ ↦ rfl) hdef' (ht.evalFamilies D j (fun _ _ ↦ rfl)) hF hFl p hJ hZ hts ha hb
    hH d M hreg hB hs hac
  have hY : Y = X.image (Site.cast D.size_eq_N0) := by
    ext x
    obtain ⟨y, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    refine (CoreTerm.mem_oldTerm_support (t := t) (D := D) (hn := j) (c := Φ.c) (lam := lam)
      (Ωb := Ωb) (i := .inr r) y).trans ?_
    constructor
    · exact fun hy ↦ Finset.mem_image.mpr ⟨y, Finset.mem_inter.mpr hy, rfl⟩
    · intro hy
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hy
      obtain rfl := Site.cast_injective D.size_eq_N0 he
      exact Finset.mem_inter.mp hz
  have he : (keptPair Φ.D₀.toSeqDom Φ.c.hG (C.toTorus X) Y P₀.Ub H' 1).EqInner
      (PairOn.ofCurrent (aC D.toSeqDom) Φ.c.hG Y ((V'.gauge (w * k)⁻¹).cast D.size_eq_N0)) := by
    rw [hW, hY]
    exact hmove.keptPair_one Φ.D₀ Φ.c.hG hX hv (by norm_num : (0 : ℝ) ≤ 16) hAd
  have h₁ := (hdef'.1.inner F p _ _ (d.rotation 1) (d.field 1) he.1 he.2).2
  have h₀ : o.B o.X (keptPair Φ.D₀.toSeqDom Φ.c.hG (C.toTorus X) Y P₀.Ub H' 0)
      F p (d.rotation 0) (d.field 0) = plain := by
    have hz := keptPair_zero (S := Φ.D₀.toSeqDom) (hG := Φ.c.hG) (C.toTorus X) Y P₀.Ub H'
    have e₁ := congrArg (fun q ↦ o.B o.X q F p (d.rotation 0) (d.field 0)) hz
    refine e₁.trans ?_
    rw [hW, hs.zero.1, hs.zero.2]
    rfl
  rw [← h₀, ← h₁]
  exact hdisc

end CoreLean.WilsonLoop

end
