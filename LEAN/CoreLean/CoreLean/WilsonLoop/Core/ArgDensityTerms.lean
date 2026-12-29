module

public import CoreLean.WilsonLoop.Core.ArgRangedTerms
public import CoreLean.WilsonLoop.Core.DensityTermIn

@[expose] public section

/-!
# The potential of the old terms of a density at the arguments of a step

Core, `prop:boundary-potentials-pairs`, for the boundary and relic terms of a term of the density.

* `CoreTerm.oldWeight`: the weights of the old terms: `B₀` for a boundary term, zero for one which vanishes identically, and the numbers `W_m` for the relic terms of the scale `m`.
* `CoreTerm.IsDensityTerm.oldTerm_isLe`: the bound of a boundary term, where it is defined.
* `CoreTerm.IsDensityTerm.isArgPotential`: the potential with the domain `Y'`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {R₀ : ℕ} [NeZero R₀]

namespace CoreTerm

variable (t : CoreTerm C G n) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hn : n ≤ D.toSeqDom.k)

/-- **The weights of the old terms**: `B₀` for a boundary term, zero if it vanishes identically, and `W_m` for the relic term of a region of the scale `m`. -/
def oldWeight (B₀ : ℝ) (Wr : ℕ → ℝ) : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics} → ℝ
  | .inl i => if (t.oldFamily D hn (.inl i)).VanishesAt i.2 then 0 else B₀
  | .inr r => Wr r.1.1

variable {t D hn} {B₀ : ℝ} {Wr : ℕ → ℝ}

omit [NeZero N] [CompactSpace G.carrier] in
theorem oldWeight_nonneg (hB₀ : 0 ≤ B₀) (hW : ∀ m, 0 ≤ Wr m) (i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}) : 0 ≤ t.oldWeight D hn B₀ Wr i := by
  rcases i with i | r
  · by_cases hv : (t.oldFamily D hn (.inl i)).VanishesAt i.2
    · exact (ite_eq_left hv : t.oldWeight D hn B₀ Wr (.inl i) = 0).ge
    · exact hB₀.trans (ite_eq_right hv : t.oldWeight D hn B₀ Wr (.inl i) = B₀).ge
  · exact hW _

omit [NeZero N] [CompactSpace G.carrier] in
theorem oldWeight_inl_le (hB₀ : 0 ≤ B₀) (i : FinerIdx (S := D.toSeqDom) hn) : t.oldWeight D hn B₀ Wr (.inl i) ≤ B₀ := by
  by_cases hv : (t.oldFamily D hn (.inl i)).VanishesAt i.2
  · exact (ite_eq_left hv : t.oldWeight D hn B₀ Wr (.inl i) = 0).le.trans hB₀
  · exact (ite_eq_right hv : t.oldWeight D hn B₀ Wr (.inl i) = B₀).le

variable {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

/-- **The bound of an old boundary term where it is defined**, with its weight: a term which vanishes identically has the bound zero. -/
theorem IsDensityTerm.oldTerm_isLe (h : t.IsDensityTerm c Dc Sp) {hG : G.LieInput} {j : ℕ} {lam c₀ α β ts E : ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))}
    {i : FinerIdx (S := D.toSeqDom) hn} (hi : .inl i ∈ TermAction.bdSet t.label D hn) {hj : (t.oldTerm c D hn lam Ωb (.inl i)).j ≤ j}
    {fl : ScaleForms N (SequenceAverages.N0 D.toSeqDom)} {p : t.Pending} {Xd Zs : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {x : RepArgs N (SequenceAverages.N0 D.toSeqDom) j}
    (hx : (t.oldTerm c D hn lam Ωb (.inl i)).IsRead hG hj c₀ α fl p Xd Zs β ts E x) :
    (t.oldTerm c D hn lam Ωb (.inl i)).IsLe hG hj fl p Xd Zs β ts E (t.oldWeight D hn c.B₀ Wr (.inl i) * Real.exp (-(c.κ * i.size))) x := by
  intro H hH s hs h1 h2
  have hdom := (hx.dom H hH s hs h1 h2).2.1
  obtain ⟨j', X, hX, rfl⟩ := exists_of_mem_bdSet_inl hi
  unfold OldTerm.fn
  rw [ite_eq_right (show ¬ (t.oldTerm c D hn lam Ωb (.inl ⟨j'.succ, X⟩)).relic from Bool.false_ne_true), sub_zero]
  by_cases hv : (t.oldFamily D hn (.inl ⟨j'.succ, X⟩)).VanishesAt X
  · have k1 : ∀ F p, ∀ s ∈ ((t.bFamily j').cut t.label.support).domain X F p, ‖(t.bFamily j').cut t.label.support X s.1 F p s.2.1 s.2.2‖ ≤ 0 :=
      fun F p s hs => (norm_eq_zero.2 (hv F p _ hs)).le
    have k2 := BoundaryFamily.castGrid_norm_le k1 D.size_eq_N0 (FinerIdx.grid (S := D.toSeqDom) hn j'.succ) rfl (TermAction.sameCubes_grid D hn ⟨j'.succ, X⟩) _ _ _ hdom.1
    have e : t.oldWeight D hn c.B₀ Wr (.inl ⟨j'.succ, X⟩) = 0 := ite_eq_left hv
    exact LE.le.trans k2 (mul_nonneg e.ge (Real.exp_nonneg _))
  · have k2 := h.oldTerm_norm_le lam Ωb j' hX _ _ _ hdom
    have e : t.oldWeight D hn c.B₀ Wr (.inl ⟨j'.succ, X⟩) = c.B₀ := ite_eq_right hv
    have hconn : IsConn X := (h.oldFamily_facts hi).1
    have e2 : (C.pi (j' + 1) (t.label.succ_le_k j')).linSize X = FinerIdx.size (S := D.toSeqDom) (hn := hn) ⟨j'.succ, X⟩ :=
      (CubeGrid.linSize_eq_size (C.pi (j' + 1) (t.label.succ_le_k j')) hconn).trans (CubeGrid.linSize_eq_size (FinerIdx.grid (S := D.toSeqDom) hn j'.succ) (X := X) hconn).symm
    exact LE.le.trans k2 (le_of_eq (congrArg₂ (· * ·) e.symm (congrArg Real.exp ((neg_mul _ _).trans (congrArg (fun q => -(c.κ * q)) e2)))))

variable {j : ℕ} {hG : G.LieInput} {rM : ℝ} {F : WalkNums} {hj : n < D.toSeqDom.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {Q : PairSetting hG D.toSeqDom}
  {U : Config N (SequenceAverages.N0 D.toSeqDom)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)]
  {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Y D₀ : Finset (Site (SequenceAverages.N0 D.toSeqDom))}
  {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom))} {An : Finset (Site (SequenceAverages.N0 D.toSeqDom))}
  {fl : ScaleForms N (SequenceAverages.N0 D.toSeqDom)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 D.toSeqDom) j)} {a : RepArgs N (SequenceAverages.N0 D.toSeqDom) j → Fd N D.toSeqDom n}
  {R : Set (Bd D.toSeqDom n)} {s s' g Bb : ℝ} {Yt Ys : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {βd t₀ n' γ₀ : ℝ} {Y' : Finset (scaleGrid D.toSeqDom n).Idx}

/-- **The potential of the old boundary and relic terms of a density with the domain `Y'`** (`prop:boundary-potentials-pairs`): at the arguments at which the terms with `X̂ ⊂ Y'` are defined, and
the relic terms have the variation `W_m`. -/
theorem IsDensityTerm.isArgPotential (h : t.IsDensityTerm c Dc Sp) (hc : t.HasCountableBoundaryTerms) (hr : RangedArgs hG O Y D₀ Rb An fl 𝒟 a R s s' g Bb Yt Ys βd t₀ n' γ₀ Y')
    {h₀ : ℕ} {c₀ C₀ αm r : ℝ} (K : MoveConst G h₀ c₀ C₀) (hSq : MoveSeq h₀ (oldSeq D.toSeqDom n)) (hlog : G.IsLogRadius r) (hc₀ : c₀ ≤ 1 / 2) (hcr : 2 * c₀ ≤ r)
    (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O g s')
        (hβ : F.β ≤ 1) (hLω : (C.L : ℝ) ^ 3 * layerOmega D.toSeqDom F ≤ 1)
    (hn' : 0 ≤ n') (hn1 : 6 * (C.L : ℝ) ^ 3 * n' ≤ 1)
    -- the geometry of the terms
    {hL : 15 ≤ C.L} {hRn : 11 ≤ C.R (n + 1)} {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) (D.Ω (n + 1)) (t.label.Z n)}
    (hR11 : ∀ i ≤ n + 1, 11 ≤ C.R i) (hRR : ∀ m, m + 2 ≤ n → C.eR m ≤ C.eR (m + 2) + 1) (hD : ∀ i ≤ n, D.Ω i = t.label.Ω i) (hB₀ : 0 ≤ c.B₀) (hW0 : ∀ m, 0 ≤ Wr m)
    -- the terms
    {lam : FinerIdx (S := D.toSeqDom) hj.le ⊕ {r // r ∈ t.label.relics} → ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))}
    (hjo : ∀ i, (t.oldTerm c D hj.le (lam i) Ωb i).j ≤ j) {p : t.Pending}
    (ho : ∀ i ∈ TermAction.bdSet t.label D hj.le, (t.action.bdIdx t.label D hj.le i).hat ⊆ Y' →
      (t.oldTerm c D hj.le (lam i) Ωb i).IsShaped G ∧ (t.oldTerm c D hj.le (lam i) Ωb i).IsInside (hjo i) Y D₀ Rb An)
    (hYs : ∀ i ∈ TermAction.bdSet t.label D hj.le, (t.action.bdIdx t.label D hj.le i).hat ⊆ Y' → (h.bdTerm hj hL hRn hΩ i).dom ⊆ Ys) {ts η cζ : ℝ}
    (hread : ∀ x ∈ 𝒟, ∀ i ∈ TermAction.bdSet t.label D hj.le, (t.action.bdIdx t.label D hj.le i).hat ⊆ Y' →
      (t.oldTerm c D hj.le (lam i) Ωb i).IsRead hG (hjo i) c₀ αm fl p (h.bdTerm hj hL hRn hΩ i).dom (h.bdTerm hj hL hRn hΩ i).inner F.β ts
        (nearFactor D.toSeqDom n F (4 * Label.reach C n)) x)
    (hvar : ∀ x ∈ 𝒟, ∀ r, .inr r ∈ TermAction.bdSet t.label D hj.le → (t.action.bdIdx t.label D hj.le (.inr r)).hat ⊆ Y' →
      (t.oldTerm c D hj.le (lam (.inr r)) Ωb (.inr r)).IsLe hG (hjo (.inr r)) fl p (h.bdTerm hj hL hRn hΩ (.inr r)).dom (h.bdTerm hj hL hRn hΩ (.inr r)).inner F.β ts
        (nearFactor D.toSeqDom n F (4 * Label.reach C n)) (Wr r.1.1) x)
    (hκ₂ : 5 * (kappaC + 7) ≤ c.κ) (hκp : 2 ^ 10 * c.κ ≤ κp) (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ D.toSeqDom n)) X, ZetaBounds D.toSeqDom X n cζ (StepCubes.stepZeta D.toSeqDom n k)) {b : ℝ}
    (hb : 2 ^ 27 * (1 + 3 * cζ) * (η / ts) * (nearFactor D.toSeqDom n F (4 * Label.reach C n) * ∑ i : Fin (n + 1), (C.L : ℝ) ^ (4 * (n - (i : ℕ))) *
      ((C.L : ℝ) ^ 3 * layerOmega D.toSeqDom F) ^ (n - (i : ℕ) - 1) * (c.B₀ * (2 * PolymerGrid.D7) +
          (Wr i + (C.L : ℝ) ^ 4 * Wr ((i : ℕ) - 1))) + PolymerGrid.D7 * c.B₀) *
        Real.exp (-(4 / 5 * c.κ * linearSize D.toSeqDom n (gset D.toSeqDom n Y'))) ≤ b) :
    IsArgPotential hG Y D₀ Rb An fl 𝒟 R s (fun x B => boundaryPot O (RepArgs.quad (T := WalkFamilies.walkSeq D.toSeqDom n mw hmw' hC) x) g (B + a x) (TermAction.bdSet t.label D hj.le)
      (fun i => (h.bdTerm hj hL hRn hΩ i).withΦ ((t.oldTerm c D hj.le (lam i) Ωb i).fn hG (hjo i) fl p (h.bdTerm hj hL hRn hΩ i).dom x)
        ((t.oldTerm c D hj.le (lam i) Ωb i).formReads x)) Y') b := by
  have hidx : ∀ i ∈ TermAction.bdSet t.label D hj.le, (h.bdTerm hj hL hRn hΩ i).idx = t.action.bdIdx t.label D hj.le i := fun i hi =>
    (congrArg BoundaryTerm.idx (h.bdTerm_eq (hn1 := hj) (hL := hL) (hR := hRn) (hΩ := hΩ) hi)).trans rfl
  refine hr.oldTerms (αm := αm) (w := t.oldWeight D hj.le c.B₀ Wr) (near := t.IsNearTerm D hj) K hSq hlog hc₀ hcr hle hκ hmM hR ((by norm_num : 11 ≤ 15).trans hL) hβ hLω hn' hn1
    (h.bdTerm_geometry hc t.formation.confinedRelics hR11 hRR hD (oldWeight_nonneg hB₀ hW0) hW0 hB₀ (fun i => oldWeight_inl_le hB₀ i) (fun j' X hv => ite_eq_left hv) fun r => le_rfl)
    hjo (fun i hi hY => ho i hi (hidx i hi ▸ hY)) (fun i hi hY => hYs i hi (hidx i hi ▸ hY)) (fun x hx _ i hi hY => ?_) hκ₂ hκp hη0 hη hη₀ hcζ hζ hb
  have hY' := hidx i hi ▸ hY
  refine ⟨hread x hx i hi hY', ?_⟩
  rw [hidx i hi]
  rcases i with i | r
  · exact h.oldTerm_isLe hi (hread x hx _ hi hY')
  · have h0 : (t.action.bdIdx t.label D hj.le (.inr r)).size = 0 := by
      refine le_antisymm ?_ (FinerIdx.size_nonneg _)
      have h1 := linSize_le_card (g := FinerIdx.grid (S := D.toSeqDom) hj.le (t.action.bdIdx t.label D hj.le (.inr r)).1) (h.oldFamily_facts hi).1
      have h2 : ((t.action.bdIdx t.label D hj.le (.inr r)).2.card : ℝ) = 1 := by exact_mod_cast Finset.card_singleton _
      rw [h2, sub_self, mul_zero] at h1
      exact h1
    rw [h0, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact hvar x hx r hi hY'

end CoreTerm

end CoreLean.WilsonLoop

end
