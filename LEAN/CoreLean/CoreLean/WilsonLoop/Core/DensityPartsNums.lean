module

public import CoreLean.WilsonLoop.Core.DensityStepParts
public import CoreLean.WilsonLoop.Core.StepFieldNums
public import CoreLean.WilsonLoop.Core.StepFieldAdm
public import CoreLean.WilsonLoop.Core.StepRadiiBounds
public import CoreLean.LAStepSizes

@[expose] public section

/-!
# The potentials of a step from the density, for small `γ`

Core (`BALABAN_CORE.tex`), `eq:step-potentials` with the proof of `thm:step-density` ("The conditions which hold for small `γ`"): the potentials of a step with the old terms of a density have the
properties `StepParts` which the numbers `P(X)` use, with an arbitrarily small bound `ε₂` of the old terms, if the radii of the arguments are small and `γ` is small.

* `exists_gamma_stepParts`: **the theorem.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair
open Cubes CubeGrid Blocks
open HistoryTests.BoundaryChangeStep

/-- **The potentials `V₀` of the steps of a density hold for `γ`**: at admissible numbers for `γ` the three kinds of potentials are the parts `StepParts` with the bound `τ`, if the sum of the radii of the
arguments is at most `c₂`; and so are they at a free outer field of the same size (`RepArgs.freeOuterFd`). -/
def StepPartsHold {N : ℕ} [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier] (R₀ : SeqDom) (rM : ℝ) (m₁ : ℕ) (D : ThresholdData) (F : WalkNums) (e mw : ℕ)
    (γF κp c₁₂ C₁₉ K₂ κ₀ KD f cρ βw B₀ ct τ cζ c₂ γ : ℝ) (hγ : 0 < γ) : Prop :=
  ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = R₀.L → C.eM = e →
    ∀ {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {c : DensityConstants C G}
      {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ}
      (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW S.seqDom.collarDomain)
      (hLR : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ) (OD : OldTermData S.seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
      {ρr : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒞 : StepCouplings ρr (hst.toStepGeometry hLR Q hQ OD hNt) α₀ α₁ E₀}
      {hj : n < S.seqDom.k} {hmw' : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {Bv a₃ a₅ αb C₁₇ : ℝ}
      {O : StepObjs S.P.hG rM F (S := (hst.toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC (hst.toStepGeometry hLR Q hQ OD hNt).ΩD
        (hst.toStepGeometry hLR Q hQ OD hNt).Q (hst.toStepGeometry hLR Q hQ OD hNt).D.U γF Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {Λ : Finset (C.r (n + 1) hk).Idx} {Λ₀ : Finset (scaleGrid (hst.toStepGeometry hLR Q hQ OD hNt).S (n + 1)).Idx}
      {Sb Tc Bw : Set (Bd (hst.toStepGeometry hLR Q hQ OD hNt).S n)} {Bo Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {An : Finset (Site (SequenceAverages.N0 S.seqDom))}
      {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {δ : Fin (n + 1) → ℝ} {t₀ n' γ₀ θ φ₁ φ₂ ϑ E : ℝ} {X : Finset (C.pi (n + 1) hk).Idx}
      -- the classes of the second family
      {𝒜r : Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}
      (_ : ∀ Y : Finset (scaleGrid S.seqDom n).Idx, coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx) → ReadsClass (hst.toStepGeometry hLR Q hQ OD hNt) 𝒞.T (gset S.seqDom n Y) 𝒜r)
      -- the density
      (h : t.IsDensityTerm c Dc Sp) (_ : t.HasCountableBoundaryTerms) {hL : 15 ≤ C.L} {hRn : 11 ≤ C.R (n + 1)}
      {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n)}
      {lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))}
      (_ : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj),
        (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).B.HasShapeAt G (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).X Ωb
          ⟨c.rotationRadius, lam i, c.boundaryFieldRadius⟩ (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).geo
          (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).Sd (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).ad
          (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).An)
      (_ : ∀ (l : Fin (n + 1)) μ (x : Site C.size), (μ, x) ∈ t.formation.boundaryBonds (l + 1) →
        (∃ A ∈ (t.label.step σ S.hLR).boundaryFieldReach (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X, x ∈ A ∧ x + C.L ^ (l : ℕ) • unit _ μ ∈ A) →
          (μ, x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ Rb l)
      (_ : ∀ q ∈ (t.label.step σ S.hLR).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites X), ∀ y ∈ C.relicAnchors q, y ∈ (t.label.step σ S.hLR).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X → y ∈ t.label.support →
        y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ An)
      -- the sets
      (_ : Λ ⊆ C.cascadeStart hk σ.region σ.R) (_ : σ.newΛ = Λ) {Sbb : ℕ → Set (Fin 4 × Site C.size)} (_ : Sbb (n + 1) = (t.label.step σ S.hLR).boundaryBonds (n + 1))
      (_ : S.readRecs Sbb (C.R (n + 1) / 8 + 1) X (Fin.last n) ⊆ Rb (Fin.last n)) (_ : Sb ⊆ bStarO S.seqDom n) (_ : ∀ b ∈ Bw, fineRec hmw' hC b ∈ Bo (Fin.last n))
      -- the block sizes
      (_ : 8 ≤ C.M) (_ : ∀ i ≤ n + 1, 24 ≤ C.R i) (_ : (24 + 2 * F.RW) * C.L ^ mw * C.L ≤ C.L ^ C.eM) (_ : 6 * C.L * (21 * C.L) * C.L ^ m₁ ≤ C.L ^ mw) (_ : 10 * C.L ^ C.eM < C.L ^ C.mT)
      {m₂ R₁ : ℕ} {CS δ₀ : ℝ} (_ : StepSizes S.seqDom n mw hmw' hC (F.δ / 4) m₂ R₁ CS δ₀) (_ : MoveSeq (hS R₀) (oldSeq S.seqDom n)) (_ : 3 ≤ mw)
      (_ : (C.L : ℝ) ^ 12 * layerOmega S.seqDom mw F ≤ 1 / 2)
      -- the constants of the density
      (_ : κ ≤ c.κ) (_ : 5 * (kappaC + 7) ≤ c.κ) (_ : 2 ^ 10 * c.κ ≤ κp) (_ : F.β ≤ Q.βd) (_ : Q.βd < 1) (_ : c.B₀ = B₀) (_ : ∀ i ≤ n, 0 ≤ c.ϱ i ∧ c.ϱ i ≤ s.ĝ i ^ κ₀)
      (_ : c.collection.depthConstant { D with γ := γ, γ_pos := hγ } C f cρ ≤ KD) (_ : ∀ i ≤ n, c.collection.ρ₀ i = s.α₀ i / f) (_ : ∀ i ≤ n, c.collection.ρ₁ i = s.α₁ i / f)
      (_ : ∀ i ≤ n, c.collection.ρ₂ i = cρ * c.collection.ρ₀ i) (_ : ∀ j < n, |(Dc.coupling j ^ 2)⁻¹ - (Dc.coupling (j + 1) ^ 2)⁻¹| ≤ βw)
      (_ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S.seqDom n)) X, ZetaBounds S.seqDom X n cζ (StepCubes.stepZeta S.seqDom n k))
      -- the move of the old terms
      {c₀ C₀ αm r : ℝ} (_ : MoveConst G (hS R₀) c₀ C₀) (_ : G.IsLogRadius r) (_ : c₀ ≤ 1 / 2) (_ : 2 * c₀ ≤ r)
      -- the numbers of the step
      (_ : 𝒞.g = s.g n) (_ : E = s.ϑ n / s.g n) (_ : 0 ≤ δ (Fin.last n)) (_ : δ (Fin.last n) ≤ 1 / 32) (_ : 0 ≤ φ₂) (_ : 0 ≤ θ)
      (_ : (1 + θ) * (φ₂ + 5 * ((s.g n)⁻¹ * δ (Fin.last n))) ≤ 2 * K₂ * E + 1) (_ : (8 / 3 + 2 * K₂) * s.ϑ n ≤ 𝔫.εf) (_ : 0 ≤ t₀) (_ : 0 ≤ n') (_ : 0 ≤ γ₀) (_ : t₀ + n' + γ₀ ≤ c₂)
      {ts : ℝ} (_ : ct * s.α₀ n ≤ ts) {Kb : ℕ → ℝ} (_ : ∀ m, 0 ≤ Kb m) (_ : ∀ i, Kb i ≤ 2 * c.B₀ * relicCount C s.ĝ i),
      StepParts 𝔫 𝒞 O Λ₀ (fun Y => coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
        (fun Fl Y x => x.cutOuterFd S.P.hG hmw' hC 𝒞.g ϑ {b | b ∈ S.castBonds S.boundaryBonds} Tc Bw (S₀ S.seqDom n (bStarO S.seqDom n) Y) (Fin.last n) Fl)
        (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) (fun i => (t.action.rFam (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).onPairs i.2) h.rIdx_reads
        (fun x => nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm))
        (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) (S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb) Sb
        (S.termSites (C.R (n + 1) / 8 + 1) X) (S.termSites (C.R (n + 1) / 8 + 1) X ∩ S.labelSites) Rb An
        (boundedArgs S.P.hG S.seqDom (S.fieldZone (C.R (n + 1) / 8 + 1) X) (S.formZone (C.R (n + 1) / 8 + 1) X) Q.βd t₀ n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ (Fin.last n) Nb
          (S.oldTermsDomain (hj := hj) S.P.hG h hL hRn hΩ lam Ωb X c₀ αm F.β ts (nearFactor S.seqDom n F (4 * Label.reach C n)) Kb 𝒜r))
        t₀ n' γ₀ (5 / 3 * E) ((1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ (Fin.last n)))) τ ∧
      StepParts 𝔫 𝒞 O Λ₀ (fun Y => coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
        (fun _ Y x => x.freeOuterFd hmw' hC Bw (S₀ S.seqDom n (bStarO S.seqDom n) Y) (Fin.last n))
        (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) (fun i => (t.action.rFam (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).onPairs i.2) h.rIdx_reads
        (fun x => nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm))
        (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) (S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb) Sb
        (S.termSites (C.R (n + 1) / 8 + 1) X) (S.termSites (C.R (n + 1) / 8 + 1) X ∩ S.labelSites) (fun _ => Set.univ) An
        (fun Fl p => freeArgs S.P.hG S.seqDom hmw' hC (S.fieldZone (C.R (n + 1) / 8 + 1) X) (S.formZone (C.R (n + 1) / 8 + 1) X) Q.βd t₀ n' γ₀ ((1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ (Fin.last n)))) Bw
          (Fin.last n) (S.oldTermsDomain (hj := hj) S.P.hG h hL hRn hΩ lam Ωb X c₀ αm F.β ts (nearFactor S.seqDom n F (4 * Label.reach C n)) Kb 𝒜r Fl p))
        t₀ n' γ₀ (5 / 3 * E) ((1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ (Fin.last n)))) τ

/-- **The potentials of a step from a density, for small `γ`.** The number `c₁` bounds the size of the cubes of the walks, and `m₁` the exponent of the blocks; then the constants of the density, the
bound `τ` of the old terms, the room `c₂` for the radii of the arguments, and `γ` are chosen in this order. With `E = ϑ_n/g_n` the inner field has the threshold `(5/3)E` and the outer field is at most
`2K₂E + 1`. -/
theorem exists_gamma_stepParts {N : ℕ} [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier] (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (h33 : 33 ≤ R₀.L) (rM : ℝ) (hrM : 0 < rM) :
    ∃ (c₁ Cb : ℝ) (m₁ : ℕ), 0 < c₁ ∧ 0 < Cb ∧ ∀ (D : ThresholdData), 1 / 2 < D.p₀ → D.p₀ + 2 < D.q₀ → D.q₁ = D.q₀ →
    ∀ {F : WalkNums} {e mw : ℕ} {γF κp c₁₂ C₁₉ K₂ κ₀ KD f cρ βw B₀ ct τ cζ : ℝ}, F.ccube ≤ c₁ → F.RW ≠ F.RX → 0 < γF → 0 < κp → 0 < c₁₂ → 0 ≤ C₁₉ → 0 < K₂ → 5 < κ₀ → 0 < f → 0 < cρ →
      0 ≤ βw → 0 ≤ B₀ → 0 < ct → 0 < τ → 0 ≤ cζ →
    ∃ c₂ γ₅ : ℝ, 0 < c₂ ∧ 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → StepPartsHold G R₀ rM m₁ D F e mw γF κp c₁₂ C₁₉ K₂ κ₀ KD f cρ βw B₀ ct τ cζ c₂ γ hγ := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hh : 28 ≤ 2 * hS R₀ + 1 := by have := SequenceAverages.L_eq R₀; omega
  have hle : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨c5', B2', m₁, hc5, hB2, HA⟩ := exists_collected_admissible G hG hGc hconn R₀ (by omega)
  obtain ⟨ca, Cb, rs₁, hca, hCb, hrs₁, HF⟩ := exists_fieldNums G hG hGc hN (hS R₀) hh rM hrM
  obtain ⟨cb, C₂, hcb, hC₂, HR⟩ := exists_isRowsMap G hGc hN (hS R₀) hh rM hrM
  -- the room for the rows
  have ha7 : 0 < a7 (hS R₀) rM := a7_pos hrM
  have hL0 : 0 ≤ Lr (hS R₀) := (Lr_pos _).le
  have hCul : 0 ≤ Cul (hS R₀) rM := by unfold Cul; positivity
  obtain ⟨K₃, hK₃⟩ : ∃ K, K = 1 + 2 * Lr (hS R₀) ^ 3 * C₂ := ⟨_, rfl⟩
  have h3 : 0 < K₃ := by rw [hK₃]; positivity
  obtain ⟨d, hd⟩ : ∃ d, d = min (a7 (hS R₀) rM / 2) (min 1 (a7 (hS R₀) rM / (Cul (hS R₀) rM + 1))) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; exact lt_min (half_pos ha7) (lt_min one_pos (div_pos ha7 (by linarith only [hCul])))
  have hd1 : d < a7 (hS R₀) rM := (hd ▸ min_le_left _ _ : d ≤ _).trans_lt (half_lt_self ha7)
  have hd2 : d ≤ 1 := hd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : Cul (hS R₀) rM * d ≤ a7 (hS R₀) rM := by
    have h4 : d ≤ a7 (hS R₀) rM / (Cul (hS R₀) rM + 1) := hd ▸ (min_le_right _ _).trans (min_le_right _ _)
    have h5 := (le_div_iff₀ (by linarith only [hCul])).1 h4
    linarith only [h5, hd0]
  refine ⟨min ca (min cb (1 / 48)), Cb, m₁, lt_min hca (lt_min hcb (by norm_num)), hCb, ?_⟩
  intro D hp₀ hq hq₁ F e mw γF κp c₁₂ C₁₉ K₂ κ₀ KD f cρ βw B₀ ct τ cζ hcc hRWX hγF hκp hc₁₂ hC19 hK₂ hκ₀ hf hcρ hβw hB₀ hct hτ hcζ
  have hKε : 0 < 8 / 3 + 2 * K₂ := by positivity
  obtain ⟨γ₁, g1, g1', H₁⟩ := exists_gamma_stepOld D hp₀ hq hq₁ R₀.L e (δ := F.δ) (κ₀ := κ₀) (KD := KD) (f := f) (c := cρ) (cζ := cζ) (βw := βw) (B₀ := B₀) (κp := κp) (C₁₉ := C₁₉) (Cb := Cb)
    (Kε := 8 / 3 + 2 * K₂) (c₁₂ := c₁₂) (rs := min rs₁ (d / K₃)) (ct := ct) (τ := τ) F.δ_pos hκ₀ hf hcρ hcζ hβw hB₀ hC19 hCb.le hKε hc₁₂ (lt_min hrs₁ (div_pos hd0 h3)) hct hτ
  obtain ⟨γ₂, g2, -, H₂⟩ := exists_gamma_outer D (by linarith only [hp₀]) hq₁ (E₁ := 1) (cR := 1) (Ct := 0) (Cs := 0) (cs := 1) one_pos le_rfl le_rfl one_pos
  -- the room for the radii
  obtain ⟨Lz, hLz⟩ : ∃ Lz : ℝ, Lz = R₀.L := ⟨_, rfl⟩
  have hLz0 : 0 ≤ Lz := by rw [hLz]; positivity
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (2 * F.RW + 20) * Lz * Lz ^ mw + 2 * Lz ^ m₁ := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨P, hP⟩ : ∃ P, P = 1 + W + 2 * Lz ^ 2 * B2' * W + 2 * Lz ^ 2 + 32 * Lz ^ 3 + 5120 * Real.sqrt N := ⟨_, rfl⟩
  have p1 : 0 ≤ 2 * Lz ^ 2 * B2' * W := by positivity
  have p2 : 0 ≤ Lz ^ 2 := by positivity
  have p3 : 0 ≤ Lz ^ 3 := by positivity
  have p4 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hP0 : 0 < P := by rw [hP]; linarith only [hW0, p1, p2, p3, p4]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min c5' (min (F.cE / 2) (min (γF / 2) 1)) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; exact lt_min hc5 (lt_min (half_pos F.cE_pos) (lt_min (half_pos hγF) one_pos))
  have u1 : μ ≤ c5' := hμ ▸ min_le_left _ _
  have u2 : μ ≤ F.cE / 2 := hμ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have u3 : μ ≤ γF / 2 := hμ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have u4 : μ ≤ 1 := hμ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨μ / P, min γ₁ γ₂, div_pos hμ0 hP0, lt_min g1 g2, (min_le_left _ _).trans_lt g1', ?_⟩
  intro γ hγ hγ5 s C hs hCL heM H n hk eM₁ R₂ t σ S c Dc Sp P₀ ν κ mm B₃ εBF cloc ε₁ hst hLR Q hQ OD hNt ρr α₀ α₁ E₀ 𝔫 𝒞 hj hmw' hC Bv a₃ a₅ αb C₁₇ O Λ Λ₀ Sb Tc Bw Bo Rb An Nb δ t₀ n' γ₀ θ φ₁ φ₂ ϑ E X 𝒜r hAr
    h hcnt hL hRn hΩ lam Ωb hlam hRb hAn hΛ hnew Sbb hSbb hRbn hSb hBw hM8 hRj hMw h126 h10 m₂ R₁ CS δ₀ hsz hSq hmM hLω hκc hκ₂ hκp' hβQ hβQ1 hB hϱ hdep hρ₀ hρ₁ hρ₂ hg hζ c₀ C₀ αm r K hlog hc₀ hcr
    hgs hE hδ0 hδ hφ hθ hy hεf ht₀ hn' hγ₀ hx ts hts Kb hKb0 hKb
  have hw : Fact (S.seqDom.IsWide S.seqDom.collarDomain) := inferInstanceAs (Fact ((hst.toStepGeometry hLR Q hQ OD hNt).S.IsWide (hst.toStepGeometry hLR Q hQ OD hNt).ΩD))
  obtain ⟨-, hE1, -⟩ := H₂ γ hγ (hγ5.trans (min_le_right _ _)) hs hk
  rw [← hE] at hE1
  have hg0 : 0 < s.g n := (hs.ĝ_pos n hk.le).trans_le (hs.ĝ_le_g n hk.le)
  have hϑe : s.ϑ n = E * s.g n := by rw [hE]; exact (div_mul_cancel₀ _ hg0.ne').symm
  obtain ⟨y, hyd⟩ : ∃ y, y = (1 + θ) * (φ₂ + 5 * ((s.g n)⁻¹ * δ (Fin.last n))) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hyd]; positivity
  rw [← hyd] at hy
  have hgy : s.g n * (5 / 3 * E + y) ≤ (8 / 3 + 2 * K₂) * s.ϑ n := by
    have k1 := mul_le_mul_of_nonneg_left (by linarith only [hy, hE1] : 5 / 3 * E + y ≤ (8 / 3 + 2 * K₂) * E) hg0.le
    rw [hϑe]
    exact k1.trans (le_of_eq (by ring))
  have hE0 : 0 < E := one_pos.trans_le hE1
  have hgy0 : 0 < s.g n * (5 / 3 * E + y) := mul_pos hg0 (by linarith only [hE0, hy0])
  obtain ⟨hRR, H₃⟩ := H₁ γ hγ (hγ5.trans (min_le_left _ _)) hs hCL heM
  obtain ⟨Bb, hBb⟩ : ∃ Bb, Bb = Cb * (s.g n * (5 / 3 * E + y)) := ⟨_, rfl⟩
  obtain ⟨v1, v2, η, k1, k2, k3, k4, k5⟩ := H₃ hk (S := S.seqDom) rfl (F := F) rfl hmw' hC (hCL ▸ hLω) (R := c.collection) hdep hρ₀ hρ₁ hρ₂ (ϱ := c.ϱ) hϱ
    ((t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)).image Sigma.fst) (Bb := Bb) (ts := ts) (hBb ▸ mul_le_mul_of_nonneg_left hgy hCb.le) hts
  -- the radii of the arguments
  have hLC : (C.L : ℝ) = Lz := by rw [hLz, hCL]
  have hPx : P * (t₀ + n' + γ₀) ≤ μ := (mul_le_mul_of_nonneg_left hx hP0.le).trans_eq (mul_div_cancel₀ _ hP0.ne')
  have hPt : ∀ {a : ℝ}, 0 ≤ a → a ≤ P → ∀ {x : ℝ}, x ≤ t₀ + n' + γ₀ → a * x ≤ μ := by
    intro a ha haP x hxs
    exact ((mul_le_mul_of_nonneg_left hxs ha).trans (mul_le_mul_of_nonneg_right haP (add_nonneg (add_nonneg ht₀ hn') hγ₀))).trans hPx
  have w1 : W * t₀ ≤ c5' := (hPt hW0 (by rw [hP]; linarith only [p1, p2, p3, p4]) (by linarith only [hn', hγ₀])).trans u1
  have w2 : 2 * Lz ^ 2 * B2' * W * t₀ + Lz ^ 2 * (1 + 1) * n' < F.cE := by
    have q1 := hPt (a := 2 * Lz ^ 2 * B2' * W + 2 * Lz ^ 2) (by positivity) (by rw [hP]; linarith only [hW0, p3, p4]) (x := t₀ + n') (by linarith only [hγ₀])
    have q2 : 0 ≤ 2 * Lz ^ 2 * B2' * W * n' := mul_nonneg p1 hn'
    have q3 : 0 ≤ 2 * Lz ^ 2 * t₀ := by positivity
    have q4 := F.cE_pos
    linarith only [q1, q2, q3, q4, u2]
  have w3 : 16 * Lz ^ 3 * (1 + 1) * γ₀ < γF := by
    have q1 := hPt (a := 32 * Lz ^ 3) (by positivity) (by rw [hP]; linarith only [hW0, p1, p2, p4]) (x := γ₀) (by linarith only [ht₀, hn'])
    linarith only [q1, u3, hγF]
  have w4 : Real.sqrt N * (t₀ + 10 * n') ≤ 1 / 512 := by
    have q1 := hPt (a := 5120 * Real.sqrt N) (by positivity) (by rw [hP]; linarith only [hW0, p1, p2, p3]) (x := t₀ + n') (by linarith only [hγ₀])
    have q2 : 0 ≤ Real.sqrt N * t₀ := by positivity
    linarith only [q1, q2, u4]
  have w5 : 6 * Lz ^ 3 * n' ≤ 1 := (hPt (a := 6 * Lz ^ 3) (by positivity) (by rw [hP]; linarith only [hW0, p1, p2, p3, p4]) (x := n') (by linarith only [ht₀, hγ₀])).trans u4
  obtain ⟨ε₃, ε₄, ε₅, e3, e4, e5, e6, e7⟩ := k5 (x := Real.sqrt N * (t₀ + 10 * n')) (by positivity) w4 (by rw [hBb]; exact mul_nonneg hCb.le hgy0.le) (Kb := Kb) (hB ▸ hKb)
  -- the numbers of the source and of the rows
  have hS0 : hS S.seqDom = hS R₀ := by
    unfold hS
    exact congrArg (fun m => (m - 1) / 2) hCL
  have hr1 := (hgy.trans v1).trans (min_le_left _ _)
  have hr2 := (le_div_iff₀ h3).1 ((hgy.trans v1).trans (min_le_right _ _))
  have ey : (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ (Fin.last n))) = y := by rw [hgs, hyd]
  have hεf' : 𝒞.g * (5 / 3 * E + (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ (Fin.last n)))) ≤ 𝔫.εf := by rw [ey, hgs]; exact hgy.trans hεf
  have hrs' : 𝒞.g * (5 / 3 * E + (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ (Fin.last n)))) ≤ rs₁ := by rw [ey, hgs]; exact hr1
  have hBb' : Bb = Cb * (𝒞.g * (5 / 3 * E + (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ (Fin.last n))))) := by rw [ey, hgs]; exact hBb
  have hq' : ∀ {c' : ℝ}, F.ccube ≤ c' → ∀ q, QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γF F.β q 0 ⊆ QSmall G c' 9 q := fun hc q => qXT_zero_sub hc q
  have hR27 : 27 ≤ S.seqDom.R := le_refl 27
  have hrows : IsRowsMap O 𝒞.g (5 / 3 * E + (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ (Fin.last n)))) := by
    rw [ey, hgs]
    have ga : a7 (hS S.seqDom) rM = a7 (hS R₀) rM := by rw [hS0]
    have gc : Cul (hS S.seqDom) rM = Cul (hS R₀) rM := by rw [hS0]
    have g3 : (1 + 2 * Lr (hS S.seqDom) ^ 3 * C₂) * (s.g n * (5 / 3 * E + y)) = K₃ * (s.g n * (5 / 3 * E + y)) := by rw [hS0, ← hK₃]
    have h4 : K₃ * (s.g n * (5 / 3 * E + y)) ≤ d := (mul_comm _ _).trans_le hr2
    have h5 : 0 ≤ K₃ * (s.g n * (5 / 3 * E + y)) := mul_nonneg h3.le hgy0.le
    refine HR O hS0 hsz.lev hsz.RT2 hsz.RTw hsz.L3w hsz.threeL (le_trans (by norm_num) hR27) (hcc.trans ((min_le_right _ _).trans (min_le_left _ _))) hle hg0 (by linarith only [hE0, hy0])
      (g3.trans_lt (h4.trans_lt (hd1.trans_eq ga.symm))) ?_
    have h6 : (K₃ * (s.g n * (5 / 3 * E + y))) ^ 2 ≤ d := by
      rw [sq]
      exact (mul_le_mul h4 (h4.trans hd2) h5 hd0.le).trans_eq (mul_one d)
    refine le_of_eq_of_le (congrArg₂ (fun x y : ℝ => x * y ^ 2) gc g3) ?_
    exact ((mul_le_mul_of_nonneg_left h6 hCul).trans hd3).trans_eq ga.symm
  have hLω4 : (C.L : ℝ) ^ 4 * layerOmega S.seqDom mw F ≤ 1 / 2 := by
    have h1 : (C.L : ℝ) ^ 4 ≤ (C.L : ℝ) ^ 12 := pow_le_pow_right₀ (by exact_mod_cast C.L_pos) (by norm_num)
    exact (mul_le_mul_of_nonneg_right h1 (by unfold layerOmega; positivity)).trans hLω
  rw [← hLC] at w2 w3 w5
  rw [hW, ← hLC] at w1 w2
  exact ⟨stepParts hst hLR Q hQ OD hNt hAr h hcnt hlam hRb hAn hΛ hnew hSbb hRbn hMw hSb hBw hδ hδ0 hφ hθ (F.β_pos.le.trans hβQ) (by positivity) hεf'
    (fun Y _ hY {x} hx1 hx2 hx3 => HA O hLR h10 hMw h126 hRWX F.cE_pos le_rfl (hcc.trans ((min_le_right _ _).trans (min_le_right _ _))) hγF hβQ hβQ1 w1 w2 w3 hY hx1 hx2 hx3)
    hCb.le (fun U₁ v A hA => HF O hS0 hsz.lev hsz.RT2 hsz.RTw hsz.L3w hR27 (hq' (hcc.trans (min_le_left _ _))) hC19 hsz.R27T F.δ_pos F.β_pos.le hsz.r12
      (show 9 ≤ C.L by omega) ((Nat.mul_le_mul_left 4 (Nat.le_add_right _ 2)).trans_lt hsz.N4) hsz.RM2 hsz.RMT U₁ v 𝒞.g A hA) hrs' hBb' v2 (by omega) hM8 hRj (fun m hm => hRR m (hm.trans hk.le)) K hSq hlog hc₀ hcr hle hκp hmM hrows F.β_lt.le
    hLω4 ht₀ hn' w5 w4 (fun i => (hϱ i (Nat.lt_succ_iff.1 i.2)).1) (hB ▸ hB₀) hKb0 hβw hg hκc hκ₂ hκp' k1 k2 k3 k4 hcζ hζ e3 e4 (by rw [hB]; exact e5) e7 e6,
    stepParts_free hst hLR Q hQ OD hNt hAr h hcnt hlam hAn hΛ hnew hSbb hMw hSb (by have := 𝒞.g_pos; positivity) (F.β_pos.le.trans hβQ) (by positivity) hεf'
    (fun Y _ hY {x} hx1 hx2 hx3 => HA O hLR h10 hMw h126 hRWX F.cE_pos le_rfl (hcc.trans ((min_le_right _ _).trans (min_le_right _ _))) hγF hβQ hβQ1 w1 w2 w3 hY hx1 hx2 hx3)
    hCb.le (fun U₁ v A hA => HF O hS0 hsz.lev hsz.RT2 hsz.RTw hsz.L3w hR27 (hq' (hcc.trans (min_le_left _ _))) hC19 hsz.R27T F.δ_pos F.β_pos.le hsz.r12
      (show 9 ≤ C.L by omega) ((Nat.mul_le_mul_left 4 (Nat.le_add_right _ 2)).trans_lt hsz.N4) hsz.RM2 hsz.RMT U₁ v 𝒞.g A hA) hrs' hBb' v2 (by omega) hM8 hRj (fun m hm => hRR m (hm.trans hk.le)) K hSq hlog hc₀ hcr hle hκp hmM hrows F.β_lt.le
    hLω4 ht₀ hn' w5 w4 (fun i => (hϱ i (Nat.lt_succ_iff.1 i.2)).1) (hB ▸ hB₀) hKb0 hβw hg hκc hκ₂ hκp' k1 k2 k3 k4 hcζ hζ e3 e4 (by rw [hB]; exact e5) e7 e6⟩

end CoreLean.WilsonLoop

end
