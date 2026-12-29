module

public import CoreLean.WilsonLoop.Core.ArgRanged
public import CoreLean.WilsonLoop.Core.ArgOldTerms
public import CoreLean.WilsonLoop.Core.OldTermBound

@[expose] public section

/-!
# The potential of the old boundary terms at the arguments of a step

Core, `prop:boundary-potentials`, `prop:boundary-potentials-pairs`, `lem:boundary-geometry`.

* `TermGeometry`: the hypotheses of `prop:boundary-potentials` on the sets, the layers, and the number of the terms; they do not depend on the functions of the terms.
* `RangedArgs.boundarySetting`, `RangedArgs.oldTerms`: the potential of the old boundary and relic terms with the domain `Y'`; the terms with a centre outside `Y'` do not
  contribute, and nothing is supposed on their functions.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {j : ℕ} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

variable (hmw' hC) in
/-- **The sets, the layers, and the number of the terms** (`lem:boundary-geometry`): the blocks of the old sequence on the set of a term have scales at most that of its layer;
the near terms and the inner sets have the distance `d₀` from `Ω_{n+1}`, and the near terms at a cube have the numbers `Nc`; the far terms are long, with weights at most `B₀`. -/
structure TermGeometry {hn : n ≤ S.k} {ι : Type*} (T : Finset ι) (τ : ι → BoundaryTerm N S n hn) (near : ι → Prop) (w : ι → ℝ) (d₀ : ℕ) (Nc : Fin (n + 1) → ℝ) (B₀ : ℝ) : Prop where
  layer : ∀ i ∈ T, ∀ x ∈ RetainedSmallField.fineSet S (τ i).dom, oldScale S n mw hmw' hC x ≤ (τ i).lay
  w_nonneg : ∀ i ∈ T, 0 ≤ w i
  d₀_pos : 0 < d₀
  ball : ∀ x, ∀ z ∈ S.Ω (n + 1), dist x z < ((d₀ + S.L ^ n : ℕ) : ℝ) * eta S.L S.k → x ∈ S.Ω n
  near_dist : ∀ i ∈ T, near i → ∀ x ∈ RetainedSmallField.fineSet S (τ i).dom, ∀ z ∈ S.Ω (n + 1),
    ((d₀ + 2 * S.L ^ n : ℕ) : ℝ) * eta S.L S.k ≤ dist (S.ef x) z
  inner_dist : ∀ i ∈ T, ∀ x ∈ RetainedSmallField.fineSet S (τ i).inner, ∀ z ∈ S.Ω (n + 1),
    ((d₀ + 2 * S.L ^ n : ℕ) : ℝ) * eta S.L S.k ≤ dist (S.ef x) z
  near_count : ∀ (i : Fin (n + 1)) (Δ : (FinerIdx.grid hn i).Idx),
    ∑ t ∈ T.filter near with max (τ t).lay (τ t).idx.1 = (i : ℕ) ∧
      Δ ∈ CubeGrid.cover (FinerIdx.grid hn (τ t).idx.1) (FinerIdx.grid hn i) (τ t).idx.2,
        w t * Real.exp (-((kappaC + 1) * (τ t).idx.size)) ≤ Nc i
  far_size : ∀ i ∈ T, ¬ near i → 6 * (S.L : ℝ) ^ (n + 1 - ((τ i).idx.1 : ℕ)) ≤ (τ i).idx.size
  far_inj : ∀ i ∈ T, ∀ i' ∈ T, ¬ near i → ¬ near i' → (τ i).idx = (τ i').idx → i = i'
  far_w : ∀ i ∈ T, ¬ near i → w i ≤ B₀
  B₀_nonneg : 0 ≤ B₀

/-- The properties pass to a part of the terms. -/
theorem TermGeometry.mono {hn : n ≤ S.k} {ι : Type*} {T T' : Finset ι} {τ : ι → BoundaryTerm N S n hn} {near : ι → Prop} {w : ι → ℝ} {d₀ : ℕ} {Nc : Fin (n + 1) → ℝ} {B₀ : ℝ}
    (h : TermGeometry hmw' hC T τ near w d₀ Nc B₀) (hT : T' ⊆ T) : TermGeometry hmw' hC T' τ near w d₀ Nc B₀ where
  layer i hi := h.layer i (hT hi)
  w_nonneg i hi := h.w_nonneg i (hT hi)
  d₀_pos := h.d₀_pos
  ball := h.ball
  near_dist i hi := h.near_dist i (hT hi)
  inner_dist i hi := h.inner_dist i (hT hi)
  near_count i Δ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.filter_subset_filter _ hT)) fun t ht _ =>
    mul_nonneg (h.w_nonneg t (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).1) (Real.exp_pos _).le).trans (h.near_count i Δ)
  far_size i hi := h.far_size i (hT hi)
  far_inj i hi i' hi' := h.far_inj i (hT hi) i' (hT hi')
  far_w i hi := h.far_w i (hT hi)
  B₀_nonneg := h.B₀_nonneg

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]

namespace RangedArgs

variable {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Y D : Finset (Site (SequenceAverages.N0 S))}
  {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {An : Finset (Site (SequenceAverages.N0 S))}
  {fl : ScaleForms N (SequenceAverages.N0 S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)} {a : RepArgs N (SequenceAverages.N0 S) j → Fd N S n}
  {R : Set (Bd S n)} {t t' g Bb : ℝ} {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t₀ n' γ₀ : ℝ} {Y' : Finset (scaleGrid S n).Idx}
  (h : RangedArgs hG O Y D Rb An fl 𝒟 a R t t' g Bb Yt Ys βd t₀ n' γ₀ Y')
  {ι : Type*} {T : Finset ι} {τ : ι → BoundaryTerm N S n hj.le} {near : ι → Prop} {w : ι → ℝ} {d₀ : ℕ} {Nc : Fin (n + 1) → ℝ} {κ B₀ η ts cζ : ℝ}
include h

/-- **The setting of the boundary terms at an argument** (`prop:boundary-potentials`), for functions which are guarded families there. -/
theorem boundarySetting (hle : G.carrier ≤ G.complexified) (hL : 11 ≤ S.L) (hβ : F.β ≤ 1) (hLω :
    (S.L : ℝ) ^ 3 * layerOmega S F ≤ 1) (hn' : 0 ≤ n')
    (hn1 : 6 * (S.L : ℝ) ^ 3 * n' ≤ 1) (hg : TermGeometry hmw' hC T τ near w d₀ Nc B₀) (hYs : ∀ i ∈ T, (τ i).dom ⊆ Ys)
    (hη0 : 0 < η) (hη : η < ts) (hη₀ : 2 * (S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S n)) X, ZetaBounds S X n cζ (StepCubes.stepZeta S n k))
    {x : RepArgs N (SequenceAverages.N0 S) j} (hx : x ∈ 𝒟) (hb : x.IsBase G) (hl : x.LieForms G) {Φ : ι → Form1 N (SequenceAverages.N0 S) → ℂ}
    (hr : ∀ i, FormReads (τ i).dom (Φ i))
    (hΦ : ∀ i ∈ T, GuardedFam hG S (τ i).dom (τ i).inner n F.β x.U ts (nearFactor S n F d₀) (Φ i) (w i * Real.exp (-(κ * (τ i).idx.size))))
    {A : Fd N S n} (hA : A ∈ SmallFd G R t) :
    BoundarySetting O x.U (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) g (A + a x) x.U x.A n' T (fun i => (τ i).withΦ (Φ i) (hr i)) near w d₀ Nc κ B₀ Bb η ts cζ Y' where
  data _ _ hiY := h.fieldData hle hx hb hl hA hiY
  nums := h.nums x hx hb hl A hA
  L11 := hL
  β_le := hβ
  Lω := hLω
  V_mem := hb.U_mem
  α_nonneg := hn'
  α_le := hn1
  pair i hi := (h.arg x hx).pairOver (preimage_mono (hYs i hi))
  layer := hg.layer
  term := hΦ
  w_nonneg := hg.w_nonneg
  η_pos := hη0
  η_lt := hη
  η₀_le := hη₀
  cζ_nonneg := hcζ
  zeta := hζ
  d₀_pos := hg.d₀_pos
  ball := hg.ball
  near_dist := hg.near_dist
  inner_dist := hg.inner_dist
  near_count := hg.near_count
  far_size := hg.far_size
  far_inj := hg.far_inj
  far_w := hg.far_w
  B₀_nonneg := hg.B₀_nonneg

/-- **The potential of the old boundary and relic terms with the domain `Y'`** (`prop:boundary-potentials-pairs`). The conditions on the terms are asked for the centres in `Y'`
only: the term has the properties of `def:other-terms`, its sets lie in those of the arguments, and at the arguments it is defined and has the bound `w_τ e^{-κd(X)}`. -/
theorem oldTerms {P : Type*} {h₀ : ℕ} {c C αm r : ℝ} (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hr : G.IsLogRadius r) (hc : c ≤ 1 / 2) (hcr : 2 * c ≤ r)
    (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O g t') (hL : 11 ≤ S.L) (hβ : F.β ≤ 1)
    (hLω : (S.L : ℝ) ^ 3 * layerOmega S F ≤ 1) (hn' : 0 ≤ n') (hn1 : 6 * (S.L : ℝ) ^ 3 * n' ≤ 1)
        (hg : TermGeometry hmw' hC T τ near w d₀ Nc B₀)
    {o : ι → OldTerm N S n P} (hjo : ∀ i, (o i).j ≤ j) {p : P} (ho : ∀ i ∈ T, (τ i).idx.hat ⊆ Y' → (o i).IsShaped G ∧ (o i).IsInside (hjo i) Y D Rb An)
    (hYs : ∀ i ∈ T, (τ i).idx.hat ⊆ Y' → (τ i).dom ⊆ Ys)
    (hread : ∀ x ∈ 𝒟, x.IsBase G → ∀ i ∈ T, (τ i).idx.hat ⊆ Y' → (o i).IsRead hG (hjo i) c αm fl p (τ i).dom (τ i).inner F.β ts (nearFactor S n F d₀) x ∧
      (o i).IsLe hG (hjo i) fl p (τ i).dom (τ i).inner F.β ts (nearFactor S n F d₀) (w i * Real.exp (-(κ * (τ i).idx.size))) x)
    (hκ₂ : 5 * (kappaC + 7) ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp) (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S n)) X, ZetaBounds S X n cζ (StepCubes.stepZeta S n k)) {b : ℝ}
    (hb : 2 ^ 27 * (1 + 3 * cζ) * (η / ts) * (nearFactor S n F d₀ * ∑ i : Fin (n + 1), (S.L : ℝ) ^ (4 * (n - (i : ℕ))) *
      ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - (i : ℕ) - 1) * Nc i + PolymerGrid.D7 * B₀) * Real.exp
          (-(4 / 5 * κ * linearSize S n (gset S n Y'))) ≤ b) :
    IsArgPotential hG Y D Rb An fl 𝒟 R t (fun x B => boundaryPot O (RepArgs.quad (T := TT) x) g (B + a x) T
      (fun i => (τ i).withΦ ((o i).fn hG (hjo i) fl p (τ i).dom x) ((o i).formReads x)) Y') b := by
  have hsub : (T.filter fun i => (τ i).idx.hat ⊆ Y') ⊆ T := Finset.filter_subset _ _
  have hY : ∀ i ∈ T.filter fun i => (τ i).idx.hat ⊆ Y', (τ i).idx.hat ⊆ Y' := fun i hi => (Finset.mem_filter.1 hi).2
  have key := isArgPotential_oldTerms (O := O) (T := T.filter fun i => (τ i).idx.hat ⊆ Y') (τ := τ) (near := near) (w := w) (d₀ := d₀) (Nc := Nc) (α := n') (κ := κ) (B₀ := B₀)
    (Bb := Bb) (η := η) (ts := ts) (cζ := cζ) (A' := fun x => x.A) (o := o) (p := p) (b := b) K hSq hr hc hcr hle hκ hmM hR h.field h.sites h.conn h.lt hjo
    (fun i hi hiY => ho i (hsub hi) hiY) (fun x hx hb i hi hiY => (hread x hx hb i (hsub hi) hiY).1)
    (fun x hx hb hl A hA => h.boundarySetting hle hL hβ hLω hn' hn1 (hg.mono hsub) (fun i hi => hYs i (hsub hi) (hY i hi)) hη0 (by linarith only [hη0, hη]) hη₀ hcζ hζ hx hb hl
      (fun i => (o i).formReads x) (fun i hi => OldTerm.guardedFam_fn K hSq hle (ho i (hsub hi) (hY i hi)).1 (Real.exp_pos _) (hread x hx hb i (hsub hi) (hY i hi)).1
        (hread x hx hb i (hsub hi) (hY i hi)).2) hA)
    (fun x hx hb hl A hA i _ hiY => h.rows_le hx hb hl hA hiY) hκ₂ hκp hη hb
  have e := fun (x : RepArgs N (SequenceAverages.N0 S) j) (A : Fd N S n) => boundaryPot_filter (O := O) (RepArgs.quad (T := TT) x) g (A + a x) T
    (fun i => (τ i).withΦ ((o i).fn hG (hjo i) fl p (τ i).dom x) ((o i).formReads x)) Y'
  simp only [e]
  exact key

end RangedArgs

end CoreLean.WilsonLoop

end
