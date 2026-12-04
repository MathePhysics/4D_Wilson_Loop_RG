import CoreLean.RetainedAdmissibleTransformation
import CoreLean.RetainedChainTransport
import CoreLean.RetainedInteriorAveragesStep
import CoreLean.SFAnalytic

/-! The representative in the axial gauge on the retained determining blocks. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedAxialRepresentative

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  LatticePaths LatticeKappa RelativeAverage RegularAverages BlockPaths
  RetainedGauge RetainedInteriorParentChain RetainedChainTransport
  RetainedCloseTransports RetainedInteriorAveragesStep SFAnalytic AxialReference

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- Real transports on determining chains, with the mean-rule exponent
bound from the domain of the group mean. -/
structure AxialTransportData (G : GaugeGroup N) (S : SeqDom) (t : TransportRule)
    (U : Cfg[S]) : Prop where
  real : ∀ (p : BPt S) j, j < p.val.1 → ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
    transportFromParent S t U j x ∈ G.carrier
  mean : ∀ (p : BPt S) j, j < p.val.1 → ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
    t = .mean → ∀ i,
      ‖expsG (averaged S U j) (embedSite[S] j (parent S j x)) (hS S)
        (parentCoordinate S j x) i‖ ≤ 1 / 512

/-- Gauge transformations fixing the determining set. -/
def FixesDetermining (S : SeqDom) (u : Fine[S] → GLN) : Prop :=
  ∀ p : BPt S, u (liftSite[S] p.val.1 (crd S p.val.1 p.val.2)) = 1

/-- The relative axial representative, with identity value at each determining centre. -/
def IsAxialRepresentative (G : GaugeGroup N) (S : SeqDom) (t : TransportRule)
    (U₀ U : Cfg[S]) (u : Fine[S] → GLN) : Prop :=
  (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ InAxialGauge S t U₀ (U.gauge u)

/-- The same concrete recursion as for the admissible transformation,
with the value at the determining centre fixed to the identity. -/
def axialBlockRepresentative (S : SeqDom) (t : TransportRule)
    (U₀ U : Cfg[S]) (p : BPt S) : ∀ j, Level[S,j] → GLN :=
  Axial.rep p.val.1 (parent S) (fun _ _ => 1)
    (transportFromParent S t U₀) (transportFromParent S t U)

def axialRepresentative (S : SeqDom) (t : TransportRule) (U₀ U : Cfg[S])
    (x : Fine[S]) : GLN :=
  axialBlockRepresentative S t U₀ U (determiningBlockOfFine S x) 0 x

/-- The logarithm domains of the averages feeding the given level bond. -/
def AverageAnalyticDomain (S : SeqDom) (U : Cfg[S]) :
    ∀ j, Fin 4 → Level[S,j] → Prop
  | 0, _, _ => True
  | j + 1, μ, y =>
    LoopsGood (averaged S U j) (embedSite[S] j y) μ (hS S) ∧
      ∀ ν z, BoxBond (embedSite[S] j y) (hS S) μ ν z → AverageAnalyticDomain S U j ν z

/-- The actual averaging and mean domains along the determining chains
where the representative is holomorphic. -/
def AxialRepresentativeAnalyticDomain (S : SeqDom) (t : TransportRule) (U : Cfg[S]) : Prop :=
  ∀ (p : BPt S) j, j < p.val.1 → ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
    let z := embedSite[S] j (parent S j x)
    let q := parentCoordinate S j x
    let V := averaged S U j
    (∀ ν w, w ∈ block z (hS S) → w + unit _ ν ∈ block z (hS S) → AverageAnalyticDomain S U j ν w) ∧
    (t = .mean →
      (∀ i, ‖((holG V z (hS S) q (enumG (hS S) q i) *
        (holG V z (hS S) q (firstG (hS S) q))⁻¹ : GLN) : Mat) - 1‖ < 1) ∧
      ‖expsG V z (hS S) q‖ < 1 / 512)

/-- The open averaging and transport charts give the analytic domain of the
axial normalisation on the determining chains. -/
theorem axialRepresentativeAnalyticDomain_of_block_charts (S : SeqDom) (U : Cfg[S])
    (hAverage : ∀ p j, j < p.val.1 → BlockAveragingChart S p j (averaged S U j))
    (hTransport : ∀ p j, j < p.val.1 → BlockTransportChart S .mean p j (averaged S U j)) :
    AxialRepresentativeAnalyticDomain S .mean U := by
  intro p j hj x hx
  have hAverageAt : ∀ l ≤ p.val.1, ∀ μ (y : Level[S,l]), levelPoint S l y ∈ S.Δy p.val →
      levelPoint S l (y + unit _ μ) ∈ S.Δy p.val → AverageAnalyticDomain S U l μ y := by
    intro l
    induction l with
    | zero => intros; trivial
    | succ l ih =>
      intro hl μ y hy hy'
      have hp := Nat.lt_of_succ_le hl
      have hk := hp.trans_le p.property.1
      have hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l :=
        (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (level_size S hk)
      let z := embedSite[S] l y
      have hMem (w : Level[S,l]) (hw : Bm z (hS S) w ∨ Bp z (hS S) μ w) :
          levelPoint S l w ∈ S.Δy p.val := by
        rcases hw with hm | hp'
        · exact bm_mem_determining_block S p hp y hy w hm
        · exact bm_mem_determining_block S p hp (y + unit _ μ) hy' w (bp_is_next_bm S hk hSize y μ w hp')
      exact ⟨hAverage p l hp μ y hy hy',
        fun ν w hw => ih hp.le ν w (hMem w hw.1) (hMem _ hw.2)⟩
  let y := parent S j x
  have hy := parent_mem_determining_block S p hj x hx
  have hsize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (level_size S (hj.trans_le p.property.1))
  have hBm (z : Level[S,j]) (hz : z ∈ block (embedSite[S] j y) (hS S)) :
      Bm (embedSite[S] j y) (hS S) z := by
    obtain ⟨w, hw, rfl⟩ := hz
    exact bm_ofs hsize hw
  refine ⟨fun ν z hz hz' => hAverageAt j hj.le ν z
    (bm_mem_determining_block S p hj y hy z (hBm _ hz))
    (bm_mem_determining_block S p hj y hy _ (hBm _ hz')), ?_⟩
  intro _
  have h := (BlockTransportChart.toOpenChart S .mean p j (averaged S U j) (hTransport p j hj)) y hy
  exact ⟨h.1 (parentCoordinate S j x), h.2 (parentCoordinate S j x)⟩

/-- The same analytic domain is available after a unitary change of gauge
of the fields on the determining blocks. -/
theorem axialRepresentativeAnalyticDomain_gauge_of_block_charts (S : SeqDom) (U : Cfg[S])
    (G : GaugeGroup N) (u : Fine[S] → GLN) (hu : ∀ x, u x ∈ G.carrier)
    (hAverage : ∀ p j, j < p.val.1 → BlockAveragingChart S p j (averaged S U j))
    (hTransport : ∀ p j, j < p.val.1 → BlockTransportChart S .mean p j (averaged S U j)) :
    AxialRepresentativeAnalyticDomain S .mean (U.gauge u) := by
  have hAvg (p : BPt S) (j : ℕ) (hj : j < p.val.1) :
      averaged S (U.gauge u) j = (averaged S U j).gauge (u ∘ liftSite[S] j) :=
    SFCov.Mpow_gauge _ _ _ U u j (hj.trans_le p.property.1).le
  apply axialRepresentativeAnalyticDomain_of_block_charts
  · intro p j hj μ y hy hy'
    rw [hAvg p j hj]
    exact (loopsGood_gauge (fun x => G.unitary _ (hu (liftSite[S] j x)))).2 (hAverage p j hj μ y hy hy')
  · intro p j hj y hy
    rw [hAvg p j hj]
    exact (goodAt_gauge (fun x => G.unitary _ (hu (liftSite[S] j x)))).2 (hTransport p j hj y hy)

universe u

/-- The complete axial representative statement on the determining blocks. -/
structure AxialRepresentativeAt (G : GaugeGroup N) (S : SeqDom) (t : TransportRule) : Prop where
  unique : ∀ U₀ U : Cfg[S], AxialTransportData G S t U₀ → AxialTransportData G S t U →
    ∃! u : Fine[S] → GLN, IsAxialRepresentative G S t U₀ U u
  representative : ∀ U₀ U : Cfg[S], AxialTransportData G S t U₀ → AxialTransportData G S t U →
    IsAxialRepresentative G S t U₀ U (axialRepresentative S t U₀ U)
  top : ∀ U₀ U : Cfg[S], FixesDetermining S (axialRepresentative S t U₀ U)
  recursion : ∀ (U₀ U : Cfg[S]) (p : BPt S) j, j < p.val.1 →
    ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val → ∀ x : Pts (hS S),
    let u := axialRepresentative S t U₀ U
    let z := embedSite[S] j y
    u (liftSite[S] j (ofs z (offP (hS S) x))) =
      (blockTransport t (averaged S U₀ j) z (hS S) x)⁻¹ * u (liftSite[S] (j + 1) y) *
        blockTransport t (averaged S U j) z (hS S) x
  locality : ∀ (U₀ U U₀' U' : Cfg[S]) (p : BPt S),
    AgreesOnDeterminingBlock S p 0 U₀ U₀' → AgreesOnDeterminingBlock S p 0 U U' →
    ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
      axialRepresentative S t U₀ U x = axialRepresentative S t U₀' U' x
  holomorphic : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U₀ U : E → Cfg[S]) (e₀ : E),
    (∀ ν x, AnalyticAt ℂ (fun e => (U₀ e ν x : Mat)) e₀) →
    (∀ ν x, AnalyticAt ℂ (fun e => (U e ν x : Mat)) e₀) →
    AxialRepresentativeAnalyticDomain S t (U₀ e₀) →
    AxialRepresentativeAnalyticDomain S t (U e₀) →
    ∀ x : Fine[S], AnalyticAt ℂ (fun e => (axialRepresentative S t (U₀ e) (U e) x : Mat)) e₀
  covariance : ∀ (U₀ U : Cfg[S]) (w : Fine[S] → GLN),
    AxialTransportData G S t U₀ → AxialTransportData G S t U →
    (∀ x, w x ∈ G.carrier) →
    (U.gauge w).gauge (axialRepresentative S t (U₀.gauge w) (U.gauge w)) =
      (U.gauge (axialRepresentative S t U₀ U)).gauge w


private theorem axial_block_rep_at_parent_centre (S : SeqDom) (t : TransportRule)
    (U₀ U : Cfg[S]) (p : BPt S) {j : ℕ} (hj : j < p.val.1) (y : Level[S,j + 1]) :
    axialBlockRepresentative S t U₀ U p j (embedSite[S] j y) =
      axialBlockRepresentative S t U₀ U p (j + 1) y := by
  have hjk := hj.trans_le p.property.1
  have hp : parent S j (embedSite[S] j y) = y := by
    simpa only [ofs_zero] using parent_of_child S hjk y 0 (AxialReference.inM_zero _)
  have hc : parentCoordinate S j (embedSite[S] j y) = ctr (hS S) := by
    simpa only [offP_ctr, ofs_zero] using parentCoordinate_child S hjk y (ctr (hS S))
  simp only [axialBlockRepresentative]
  rw [Axial.rep_of_lt hj]
  simp only [transportFromParent, hp, hc, blockTransport_at_centre, _root_.inv_one,
    one_mul, mul_one]

private theorem axial_block_rep_at_fine (S : SeqDom) (t : TransportRule) (U₀ U : Cfg[S])
    (p : BPt S) {j : ℕ} (hj : j ≤ p.val.1) (y : Level[S,j]) :
    axialBlockRepresentative S t U₀ U p 0 (liftSite[S] j y) =
      axialBlockRepresentative S t U₀ U p j y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [SFCov.ups]
    rw [ih (Nat.le_of_succ_le hj),
      axial_block_rep_at_parent_centre S t U₀ U p (Nat.lt_of_succ_le hj) y]

theorem retained_axial_representative_on_block (S : SeqDom) (t : TransportRule) (U₀ U : Cfg[S])
    (p : BPt S) {j : ℕ} (hj : j ≤ p.val.1) (y : Level[S,j])
    (hy : levelPoint S j y ∈ S.Δy p.val) :
    axialRepresentative S t U₀ U (liftSite[S] j y) =
      axialBlockRepresentative S t U₀ U p j y := by
  have hmem : S.ef (liftSite[S] j y) ∈ S.Δy p.val := by
    change levelPoint S 0 (liftSite[S] j y) ∈ _
    rw [levelPoint_ups S (hj.trans p.property.1)]
    exact hy
  rw [axialRepresentative, determiningBlockOfFine_eq S _ _ hmem]
  exact axial_block_rep_at_fine S t U₀ U p hj y

theorem retained_axial_representative_top (S : SeqDom) (t : TransportRule) (U₀ U : Cfg[S]) :
    FixesDetermining S (axialRepresentative S t U₀ U) := by
  intro p
  rw [retained_axial_representative_on_block S t U₀ U p le_rfl _ (determining_centre_mem S p)]
  exact Axial.rep_of_ge le_rfl _

private theorem child_in_determining_block (S : SeqDom) (p : BPt S) {j : ℕ} (hj : j < p.val.1)
    (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) (x : Pts (hS S)) :
    levelPoint S j (ofs (embedSite[S] j y) (offP (hS S) x)) ∈ S.Δy p.val := by
  have hjk := hj.trans_le p.property.1
  refine S.mem_Δy.mpr ⟨(block_contains_cell S p hj.succ_le y hy)
    (child_mem_parent_cell S hjk y _ (offP_inM _ _)), ?_⟩
  exact SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hjk.le _)

theorem retained_axial_representative_recursion (S : SeqDom) (t : TransportRule) (U₀ U : Cfg[S])
    (p : BPt S) {j : ℕ} (hj : j < p.val.1) (y : Level[S,j + 1])
    (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) (x : Pts (hS S)) :
    let u := axialRepresentative S t U₀ U
    let z := embedSite[S] j y
    u (liftSite[S] j (ofs z (offP (hS S) x))) =
      (blockTransport t (averaged S U₀ j) z (hS S) x)⁻¹ * u (liftSite[S] (j + 1) y) *
        blockTransport t (averaged S U j) z (hS S) x := by
  intro u z
  let w := ofs z (offP (hS S) x)
  have hjk := hj.trans_le p.property.1
  change axialRepresentative S t U₀ U (liftSite[S] j w) =
    (blockTransport t (averaged S U₀ j) z (hS S) x)⁻¹ *
      axialRepresentative S t U₀ U (liftSite[S] (j + 1) y) *
      blockTransport t (averaged S U j) z (hS S) x
  rw [retained_axial_representative_on_block S t U₀ U p hj.le w
      (child_in_determining_block S p hj y hy x),
    retained_axial_representative_on_block S t U₀ U p (Nat.succ_le_of_lt hj) y hy]
  simp only [axialBlockRepresentative]
  rw [Axial.rep_of_lt hj]
  simp only [transportFromParent,
    show parent S j w = y from parent_of_child S hjk y _ (offP_inM _ _),
    show parentCoordinate S j w = x from parentCoordinate_child S hjk y x]
  rfl

private theorem axial_block_mask (S : SeqDom) (t : TransportRule) (U₀ U : Cfg[S])
    (p : BPt S) (j : ℕ) (x : Level[S,j]) (hx : levelPoint S j x ∈ S.Δy p.val) :
    axialBlockRepresentative S t U₀ U p j x = Axial.rep p.val.1 (parent S) (fun _ _ => 1)
      (maskBlockTransport S t U₀ p) (maskBlockTransport S t U p) j x := by
  unfold axialBlockRepresentative
  refine Axial.rep_local _ _ _ _ _ _ _ _
    (fun j => {x | levelPoint S j x ∈ S.Δy p.val})
    (fun _ hj x hx => parent_mem_determining_block S p hj x hx) ?_ ?_ _ _ hx
  · intro j hj x hx
    have hx' : levelPoint S j x ∈ S.Δy p.val := hx
    have he : j < p.val.1 ∧ levelPoint S j x ∈ S.Δy p.val := ⟨hj, hx'⟩
    simp only [maskBlockTransport, ite_eq_left he, and_self]
  · intros; rfl

private theorem axial_representative_real {G : GaugeGroup N} (S : SeqDom) (t : TransportRule)
    (U₀ U : Cfg[S]) (h₀ : AxialTransportData G S t U₀) (h : AxialTransportData G S t U)
    (x : Fine[S]) : axialRepresentative S t U₀ U x ∈ G.carrier := by
  let p := determiningBlockOfFine S x
  have hx : levelPoint S 0 x ∈ S.Δy p.val := mem_determiningBlockOfFine S x
  change axialBlockRepresentative S t U₀ U p 0 x ∈ _
  rw [axial_block_mask S t U₀ U p 0 x hx]
  refine Axial.rep_mem G.carrier (fun _ _ => G.carrier.one_mem) ?_ ?_ _ _
  · intro j z
    by_cases hz : j < p.val.1 ∧ levelPoint S j z ∈ S.Δy p.val
    · rw [maskBlockTransport, ite_eq_left hz]
      exact h₀.real p j hz.1 z hz.2
    · rw [maskBlockTransport, ite_eq_right hz]
      exact G.carrier.one_mem
  · intro j z
    by_cases hz : j < p.val.1 ∧ levelPoint S j z ∈ S.Δy p.val
    · rw [maskBlockTransport, ite_eq_left hz]
      exact h.real p j hz.1 z hz.2
    · rw [maskBlockTransport, ite_eq_right hz]
      exact G.carrier.one_mem

private theorem block_gauge_on_child {G : GaugeGroup N} (S : SeqDom) (t : TransportRule)
    (U : Cfg[S]) (hU : AxialTransportData G S t U) (u : Fine[S] → GLN)
    (hu : ∀ x, u x ∈ G.carrier) (p : BPt S) {j : ℕ} (hj : j < p.val.1)
    (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) (x : Pts (hS S)) :
    let z := embedSite[S] j y
    blockTransport t (averaged S (U.gauge u) j) z (hS S) x =
      u (liftSite[S] (j + 1) y) * blockTransport t (averaged S U j) z (hS S) x *
        (u (liftSite[S] j (ofs z (offP (hS S) x))))⁻¹ := by
  intro z
  let w := ofs z (offP (hS S) x)
  let g := u ∘ liftSite[S] j
  have hjk := hj.trans_le p.property.1
  have hAvg : averaged S (U.gauge u) j = (averaged S U j).gauge g :=
    SFCov.Mpow_gauge _ _ _ U u j hjk.le
  have hE := hU.mean p j hj w (child_in_determining_block S p hj y hy x)
  have hD : t = .mean → ∀ i, ‖expsG (averaged S U j) z (hS S) x i‖ ≤ 1 / 512 := by
    rw [show parent S j w = y from parent_of_child S hjk y _ (offP_inM _ _),
      show parentCoordinate S j w = x from parentCoordinate_child S hjk y x] at hE
    exact hE
  rw [hAvg, blockTransport_unitary_covariant t (averaged S U j) g z (hS S) x
    (G.unitary _ (hu _)) hD]
  rfl

/-- A real gauge transformation preserves the admissible mean-transport
data on the determining chains. -/
theorem AxialTransportData.gauge {G : GaugeGroup N} {S : SeqDom} {t : TransportRule}
    {U : Cfg[S]} (hU : AxialTransportData G S t U) (u : Fine[S] → GLN)
    (hu : ∀ x, u x ∈ G.carrier) : AxialTransportData G S t (U.gauge u) := by
  constructor
  · intro p j hj x hx
    let y := parent S j x
    let q := parentCoordinate S j x
    have hy := parent_mem_determining_block S p hj x hx
    change blockTransport t (averaged S (U.gauge u) j) (embedSite[S] j y) (hS S) q ∈ G.carrier
    rw [block_gauge_on_child S t U hU u hu p hj y hy q]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hu _) (hU.real p j hj x hx))
      (G.carrier.inv_mem (hu _))
  · intro p j hj x hx ht i
    have hAvg : averaged S (U.gauge u) j = (averaged S U j).gauge (u ∘ liftSite[S] j) :=
      SFCov.Mpow_gauge _ _ _ U u j (hj.trans_le p.property.1).le
    rw [hAvg, expsG_gauge]
    change ‖Ad (u (liftSite[S] j (embedSite[S] j (parent S j x))))
      (expsG (averaged S U j) (embedSite[S] j (parent S j x)) (hS S)
        (parentCoordinate S j x) i)‖ ≤ 1 / 512
    rw [GaugeGroup.opNorm_Ad (hu _)]
    exact hU.mean p j hj x hx ht i

private theorem axial_representative_is_axial {G : GaugeGroup N} (S : SeqDom) (t : TransportRule)
    (U₀ U : Cfg[S]) (h₀ : AxialTransportData G S t U₀) (h : AxialTransportData G S t U) :
    InAxialGauge S t U₀ (U.gauge (axialRepresentative S t U₀ U)) := by
  intro p j hj y hy x
  let u := axialRepresentative S t U₀ U
  let z := embedSite[S] j y
  change blockTransport t (averaged S (U.gauge u) j) z (hS S) x =
    blockTransport t (averaged S U₀ j) z (hS S) x
  rw [block_gauge_on_child S t U h u (axial_representative_real S t U₀ U h₀ h) p hj y hy x]
  change u (liftSite[S] (j + 1) y) * blockTransport t (averaged S U j) z (hS S) x *
    (u (liftSite[S] j (ofs z (offP (hS S) x))))⁻¹ =
      blockTransport t (averaged S U₀ j) z (hS S) x
  have H := retained_axial_representative_recursion S t U₀ U p hj y hy x
  change u (liftSite[S] j (ofs z (offP (hS S) x))) =
    (blockTransport t (averaged S U₀ j) z (hS S) x)⁻¹ * u (liftSite[S] (j + 1) y) *
      blockTransport t (averaged S U j) z (hS S) x at H
  rw [H]
  group

private theorem axial_representative_match {G : GaugeGroup N} (S : SeqDom) (t : TransportRule)
    (U₀ U : Cfg[S]) (h : AxialTransportData G S t U)
    (v : Fine[S] → GLN) (hv : IsAxialRepresentative G S t U₀ U v) (p : BPt S)
    (j : ℕ) (hj : j ≤ p.val.1) (x : Level[S,j]) (hx : levelPoint S j x ∈ S.Δy p.val) :
    v (liftSite[S] j x) = axialBlockRepresentative S t U₀ U p j x := by
  let P := fun l => ∀ z : Level[S,l], levelPoint S l z ∈ S.Δy p.val →
    v (liftSite[S] l z) = axialBlockRepresentative S t U₀ U p l z
  refine Nat.decreasingInduction' (motive := P) ?_ hj ?_ x hx
  · intro l hl _ ih z hz
    have hlk := hl.trans_le p.property.1
    let y := parent S l z
    let q := parentCoordinate S l z
    let ζ := embedSite[S] l y
    have hy : levelPoint S (l + 1) y ∈ S.Δy p.val :=
      parent_mem_determining_block S p hl z hz
    have H := hv.2.2 p l hl y hy q
    change blockTransport t (averaged S (U.gauge v) l) ζ (hS S) q =
      blockTransport t (averaged S U₀ l) ζ (hS S) q at H
    rw [block_gauge_on_child S t U h v hv.1 p hl y hy q] at H
    change v (liftSite[S] (l + 1) y) * blockTransport t (averaged S U l) ζ (hS S) q *
      (v (liftSite[S] l (ofs ζ (offP (hS S) q))))⁻¹ =
        blockTransport t (averaged S U₀ l) ζ (hS S) q at H
    have he : z = ofs ζ (offP (hS S) q) := parentCoordinate_eq_ofs S hlk z
    rw [← he] at H
    have hRec :
        v (liftSite[S] l z) =
          (transportFromParent S t U₀ l z)⁻¹ * v (liftSite[S] (l + 1) y) *
            transportFromParent S t U l z := by
      change v (liftSite[S] l z) =
        (blockTransport t (averaged S U₀ l) ζ (hS S) q)⁻¹ * v (liftSite[S] (l + 1) y) *
          blockTransport t (averaged S U l) ζ (hS S) q
      rw [← H]
      group
    rw [hRec, ih y hy, axialBlockRepresentative, Axial.rep_of_lt hl]
  · intro z hz
    have he := at_top_eq_centre S p z hz
    subst z
    rw [hv.2.1 p, axialBlockRepresentative, Axial.rep_of_ge le_rfl]

/-- Exactly one gauge transformation fixing the determining sites sends a
configuration to the axial gauge of the reference. -/
theorem retained_axial_representative_unique {G : GaugeGroup N} (S : SeqDom)
    (t : TransportRule) (U₀ U : Cfg[S])
    (h₀ : AxialTransportData G S t U₀) (h : AxialTransportData G S t U) :
    ∃! u : Fine[S] → GLN, IsAxialRepresentative G S t U₀ U u := by
  refine ⟨axialRepresentative S t U₀ U,
    ⟨axial_representative_real S t U₀ U h₀ h, retained_axial_representative_top S t U₀ U,
      axial_representative_is_axial S t U₀ U h₀ h⟩, ?_⟩
  intro v hv
  funext x
  let p := determiningBlockOfFine S x
  exact axial_representative_match S t U₀ U h v hv p 0 (Nat.zero_le _)
    x (mem_determiningBlockOfFine S x)

/-- On each determining block the representative reads only the original
bonds whose endpoints lie in that block. -/
theorem retained_axial_representative_local (S : SeqDom) (t : TransportRule)
    (U₀ U U₀' U' : Cfg[S]) (p : BPt S)
    (h₀ : AgreesOnDeterminingBlock S p 0 U₀ U₀') (h : AgreesOnDeterminingBlock S p 0 U U')
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    axialRepresentative S t U₀ U x = axialRepresentative S t U₀' U' x := by
  have hSize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (level_size S (hj.trans_le p.property.1))
  rw [axialRepresentative, axialRepresentative, determiningBlockOfFine_eq S x p hx]
  unfold axialBlockRepresentative
  exact Axial.rep_local _ _ _ _ _ _ _ _
    (fun j => {z | levelPoint S j z ∈ S.Δy p.val})
    (fun _ hj z hz => parent_mem_determining_block S p hj z hz)
    (fun j hj z hz => ⟨transportFromParent_congr_on_determining_block S t p hSize h₀ hj z hz,
      transportFromParent_congr_on_determining_block S t p hSize h hj z hz⟩)
    (fun _ _ _ _ => rfl) 0 x hx

private theorem parent_transport_under_gauge {G : GaugeGroup N} (S : SeqDom) (t : TransportRule)
    (U : Cfg[S]) (h : AxialTransportData G S t U) (w : Fine[S] → GLN)
    (hw : ∀ x, w x ∈ G.carrier) (p : BPt S) {j : ℕ} (hj : j < p.val.1)
    (x : Level[S,j]) (hx : levelPoint S j x ∈ S.Δy p.val) :
    transportFromParent S t (U.gauge w) j x =
      w (liftSite[S] (j + 1) (parent S j x)) * transportFromParent S t U j x *
        (w (liftSite[S] j x))⁻¹ := by
  have H := block_gauge_on_child S t U h w hw p hj (parent S j x)
    (parent_mem_determining_block S p hj x hx) (parentCoordinate S j x)
  dsimp only at H
  rw [← parentCoordinate_eq_ofs S (hj.trans_le p.property.1) x] at H
  exact H

private theorem representative_conj {G : GaugeGroup N} (S : SeqDom) (t : TransportRule)
    (U₀ U : Cfg[S]) (w : Fine[S] → GLN)
    (h₀ : AxialTransportData G S t U₀) (h : AxialTransportData G S t U)
    (hw : ∀ x, w x ∈ G.carrier) (x : Fine[S]) :
    axialRepresentative S t (U₀.gauge w) (U.gauge w) x =
      w x * axialRepresentative S t U₀ U x * (w x)⁻¹ := by
  let p := determiningBlockOfFine S x
  let wL : ∀ j, Level[S,j] → GLN := fun j z => w (liftSite[S] j z)
  let a : ∀ j, Level[S,j] → GLN := transportFromParent S t U₀
  let b : ∀ j, Level[S,j] → GLN := transportFromParent S t U
  let a' : ∀ j, Level[S,j] → GLN := fun j z =>
    wL (j + 1) (parent S j z) * a j z * (wL j z)⁻¹
  let b' : ∀ j, Level[S,j] → GLN := fun j z =>
    wL (j + 1) (parent S j z) * b j z * (wL j z)⁻¹
  have hEq : axialBlockRepresentative S t (U₀.gauge w) (U.gauge w) p 0 x =
      Axial.rep p.val.1 (parent S) (fun _ _ => 1) a' b' 0 x := by
    unfold axialBlockRepresentative
    exact Axial.rep_local _ _ _ _ _ _ _ _
      (fun j => {z | levelPoint S j z ∈ S.Δy p.val})
      (fun _ hj z hz => parent_mem_determining_block S p hj z hz)
      (fun j hj z hz => ⟨parent_transport_under_gauge S t U₀ h₀ w hw p hj z hz,
        parent_transport_under_gauge S t U h w hw p hj z hz⟩) (fun _ _ _ _ => rfl) 0 x
      (mem_determiningBlockOfFine S x)
  exact hEq.trans (Axial.axial_representative_covariant (j := p.val.1) (p := parent S) a b wL 0 x)

/-- A simultaneous gauge change conjugates the axial transformation and
carries the representative of the field into the new representative. -/
theorem retained_axial_representative_covariant {G : GaugeGroup N} (S : SeqDom) (t : TransportRule)
    (U₀ U : Cfg[S]) (w : Fine[S] → GLN)
    (h₀ : AxialTransportData G S t U₀) (h : AxialTransportData G S t U)
    (hw : ∀ x, w x ∈ G.carrier) :
    (U.gauge w).gauge (axialRepresentative S t (U₀.gauge w) (U.gauge w)) =
      (U.gauge (axialRepresentative S t U₀ U)).gauge w := by
  funext ν x
  simp only [Config.gauge, representative_conj S t U₀ U w h₀ h hw]
  group


section AnalyticFamilies

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

set_option maxHeartbeats 850000 in
-- Use the local one-step analytic estimate recursively, only below the top lattice.
private theorem averaged_analytic_on_domain (S : SeqDom) (U : E → Cfg[S]) (e₀ : E)
    (hU : ∀ ν x, AnalyticAt ℂ (fun e => (U e ν x : Mat)) e₀) :
    ∀ j ≤ S.k, ∀ ν z, AverageAnalyticDomain S (U e₀) j ν z →
      AnalyticAt ℂ (fun e => (averaged S (U e) j ν z : Mat)) e₀ := by
  intro j
  induction j with
  | zero =>
    intro _ ν z _
    exact hU ν z
  | succ j ih =>
    intro hj ν z hDom
    obtain ⟨hLoop, hSub⟩ := hDom
    let y := embedSite[S] j z
    let W : E → Config N (nn (hS S) S.mT S.k j) := fun e => averaged S (U e) j
    have hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
      (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (level_size S hj)
    have hEq (e : E) : averaged S (U e) (j + 1) ν z =
        avgM (boxCfg (hS S) (W e) y ν) y ν (hS S) := by
      change Mcfg (hS S) S.mT S.k (fun _ => True) (fun W : GLN => LogM (W : Mat)) j (W e) ν z = _
      rw [Mcfg_LogM]
      exact avgM_local hSize (boxCfg_eq (hS S) (W e) y ν)
    simp only [hEq]
    refine avgM_analyticAt _ (boxCfg_analyticAt (hS S) W y ν (fun κ x hx =>
      ih (Nat.le_of_succ_le hj) κ x (hSub κ x hx))) y ν _ ?_
    exact (loopsGood_local hSize (boxCfg_eq (hS S) (W e₀) y ν)).1 hLoop

set_option maxHeartbeats 900000 in
-- Restrict the analytic transport to the bonds of the one-step block.
private theorem transportFromParent_analytic_on_domain (S : SeqDom) (t : TransportRule)
    (U : E → Cfg[S]) (e₀ : E) (hU : ∀ ν x, AnalyticAt ℂ (fun e => (U e ν x : Mat)) e₀)
    (hDom : AxialRepresentativeAnalyticDomain S t (U e₀))
    (p : BPt S) {j : ℕ} (hj : j < p.val.1) (x : Level[S,j]) (hx : levelPoint S j x ∈ S.Δy p.val) :
    AnalyticAt ℂ (fun e => (transportFromParent S t (U e) j x : Mat)) e₀ := by
  let y := embedSite[S] j (parent S j x)
  let q := parentCoordinate S j x
  let B := block y (hS S)
  let V : E → Config N (nn (hS S) S.mT S.k j) := fun e => averaged S (U e) j
  let W := fun e => extend B (V e)
  obtain ⟨hAv, hMean⟩ := hDom p j hj x hx
  have hAn : ∀ ν z, AnalyticAt ℂ (fun e => (W e ν z : Mat)) e₀ := by
    intro ν z
    dsimp only [W, extend]
    split_ifs with hz
    · exact averaged_analytic_on_domain S U e₀ hU j (hj.trans_le p.property.1).le ν z
        (hAv ν z hz.1 hz.2)
    · exact analyticAt_const
  have hHol (e : E) (Γ : Ords (offP (hS S) q)) :
      holG (W e) y (hS S) q Γ = holG (V e) y (hS S) q Γ :=
    extend_holG_of_subset (V e) y (hS S) q Γ (Set.Subset.rfl)
  cases t with
  | axial =>
    have he : (fun e => (transportFromParent S .axial (U e) j x : Mat)) =
        fun e => (holG (W e) y (hS S) q (suppOrd (hS S) q) : Mat) := by
      funext e
      exact congrArg Units.val (hHol e _).symm
    rw [he]
    exact hol_analyticAt W hAn _
  | mean =>
    have he : (fun e => (transportFromParent S .mean (U e) j x : Mat)) =
        fun e => (trans (W e) y (hS S) q : Mat) := by
      funext e
      exact congrArg Units.val (extend_trans_of_subset (V e) y (hS S) q (Set.Subset.rfl)).symm
    rw [he]
    obtain ⟨hLog, hExp⟩ := hMean rfl
    apply trans_analyticAt W hAn y (hS S) q
    · intro i
      simpa only [hHol] using hLog i
    · have he' : expsG (W e₀) y (hS S) q = expsG (V e₀) y (hS S) q := by
        funext i
        simp only [expsG, hHol]
      rwa [he']

private theorem axialBlockRepresentative_analyticAt (S : SeqDom) (t : TransportRule)
    (U₀ U : E → Cfg[S]) (e₀ : E)
    (h₀ : ∀ ν x, AnalyticAt ℂ (fun e => (U₀ e ν x : Mat)) e₀)
    (hU : ∀ ν x, AnalyticAt ℂ (fun e => (U e ν x : Mat)) e₀)
    (hD₀ : AxialRepresentativeAnalyticDomain S t (U₀ e₀))
    (hD : AxialRepresentativeAnalyticDomain S t (U e₀))
    (p : BPt S) {j : ℕ} (hj : j ≤ p.val.1) (x : Level[S,j]) (hx : levelPoint S j x ∈ S.Δy p.val) :
    AnalyticAt ℂ (fun e => (axialBlockRepresentative S t (U₀ e) (U e) p j x : Mat)) e₀ := by
  let P := fun l => ∀ z : Level[S,l], levelPoint S l z ∈ S.Δy p.val →
    AnalyticAt ℂ (fun e => (axialBlockRepresentative S t (U₀ e) (U e) p l z : Mat)) e₀
  refine Nat.decreasingInduction' (motive := P) ?_ hj ?_ x hx
  · intro l hl _ ih z hz
    have hA := transportFromParent_analytic_on_domain S t U₀ e₀ h₀ hD₀ p hl z hz
    have hB := transportFromParent_analytic_on_domain S t U e₀ hU hD p hl z hz
    have hP := ih (parent S l z) (parent_mem_determining_block S p hl z hz)
    have he : (fun e => (axialBlockRepresentative S t (U₀ e) (U e) p l z : Mat)) =
      fun e => (((transportFromParent S t (U₀ e) l z)⁻¹ : GLN) : Mat) *
        (axialBlockRepresentative S t (U₀ e) (U e) p (l + 1) (parent S l z) : Mat) *
        (transportFromParent S t (U e) l z : Mat) := by
      funext e
      have h := Axial.rep_of_lt (p := parent S) (top := fun _ _ => (1 : GLN))
        (a := transportFromParent S t (U₀ e)) (b := transportFromParent S t (U e)) hl z
      exact congrArg Units.val h
    rw [he]
    exact ((inv_analyticAt hA).fun_mul hP).fun_mul hB
  · intro z _
    have e : (fun e => (axialBlockRepresentative S t (U₀ e) (U e) p p.val.1 z : Mat)) =
        fun _ => (1 : Mat) := by
      funext e
      unfold axialBlockRepresentative
      rw [Axial.rep_of_ge le_rfl]
      exact Units.val_one
    rw [e]
    exact analyticAt_const

/-- Holomorphy in the fine fields at points of the averaging and mean domains. -/
theorem retained_axial_representative_holomorphic (S : SeqDom) (t : TransportRule)
    (U₀ U : E → Cfg[S]) (e₀ : E)
    (h₀ : ∀ ν x, AnalyticAt ℂ (fun e => (U₀ e ν x : Mat)) e₀)
    (hU : ∀ ν x, AnalyticAt ℂ (fun e => (U e ν x : Mat)) e₀)
    (hD₀ : AxialRepresentativeAnalyticDomain S t (U₀ e₀))
    (hD : AxialRepresentativeAnalyticDomain S t (U e₀)) (x : Fine[S]) :
    AnalyticAt ℂ (fun e => (axialRepresentative S t (U₀ e) (U e) x : Mat)) e₀ :=
  axialBlockRepresentative_analyticAt S t U₀ U e₀ h₀ hU hD₀ hD
    (determiningBlockOfFine S x) (Nat.zero_le _) x (mem_determiningBlockOfFine S x)

end AnalyticFamilies

/-- Existence, uniqueness, recursion, locality, holomorphy and covariance
of the representative in the axial gauge. -/
theorem retained_axial_representative (G : GaugeGroup N) (S : SeqDom) (t : TransportRule) :
    AxialRepresentativeAt G S t := by
  refine ⟨fun U₀ U h₀ h => retained_axial_representative_unique S t U₀ U h₀ h,
    fun U₀ U h₀ h => ⟨axial_representative_real S t U₀ U h₀ h,
      retained_axial_representative_top S t U₀ U, axial_representative_is_axial S t U₀ U h₀ h⟩,
    retained_axial_representative_top S t,
    fun U₀ U p _ hj y hy x => retained_axial_representative_recursion S t U₀ U p hj y hy x,
    retained_axial_representative_local S t, ?_, ?_⟩
  · intro E _ _ U₀ U e₀ h₀ h hD₀ hD x
    exact retained_axial_representative_holomorphic S t U₀ U e₀ h₀ h hD₀ hD x
  · intro U₀ U w h₀ h hw
    exact retained_axial_representative_covariant S t U₀ U w h₀ h hw

end CoreLean.RetainedAxialRepresentative
