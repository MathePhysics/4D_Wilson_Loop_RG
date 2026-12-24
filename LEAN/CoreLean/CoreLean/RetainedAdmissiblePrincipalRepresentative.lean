module

public import CoreLean.RetainedAdmissiblePrincipalLog

@[expose] public section

/-! The principal-log admissible representative on the physical determining blocks. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
open LatticePaths BlockPaths RelativeAverage Logarithm RetainedInteriorParentChain AxialReference
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "slitLog" => (fun W : GLN => principalLog (W : Mat))

/-- The two covariance equations used by the normalization and gauge
recursions with a chosen logarithm. -/
def AdmissibleTransportCovariantWith (S : SeqDom) (t : TransportRule) (log : GLN → Mat)
    (U₀ W : Cfg[S]) (u : Fine[S] → GLN) (j : ℕ) (y : Level[S,j + 1]) : Prop :=
  let z := embedSite[S] j y
  let F := admissibleFactorDataWith S t log U₀ W j
  BlockTransportCovariant t (averaged S W j) (u ∘ liftSite[S] j) z (hS S) ∧
    BlockTransportCovariant t F.1 F.2 z (hS S)

private theorem averagedGaugeWith_factorData_succ (S : SeqDom) (t : TransportRule)
    (log : GLN → Mat) (U₀ W : Cfg[S]) (u : Fine[S] → GLN)
    (j : ℕ) (hj : j < S.k) (y : Level[S,j + 1])
    (hCov : AdmissibleTransportCovariantWith S t log U₀ W u j y)
    (hAx : ∀ x, blockTransport t (averaged S (W.gauge u) j) (embedSite[S] j y) (hS S) x =
      blockTransport t (averaged S U₀ j) (embedSite[S] j y) (hS S) x)
    (hc : averagedGaugeWith S t log U₀ u j (embedSite[S] j y) =
      u (liftSite[S] j (embedSite[S] j y)) * (admissibleFactorDataWith S t log U₀ W j).2
        (embedSite[S] j y))
    (hx : ∀ x : Pts (hS S), let w := ofs (embedSite[S] j y) (offP (hS S) x)
      averagedGaugeWith S t log U₀ u j w = u (liftSite[S] j w) *
        (admissibleFactorDataWith S t log U₀ W j).2 w) :
    averagedGaugeWith S t log U₀ u (j + 1) y =
      u (liftSite[S] (j + 1) y) * (admissibleFactorDataWith S t log U₀ W (j + 1)).2 y := by
  let z := embedSite[S] j y
  let F := admissibleFactorDataWith S t log U₀ W j
  let g := u ∘ liftSite[S] j
  let T₀ := blockTransport t (averaged S U₀ j) z (hS S)
  let T := blockTransport t F.1 z (hS S)
  let v := averagedGaugeWith S t log U₀ u j
  change v z = g z * F.2 z at hc
  have hRatio (x : Pts (hS S)) :
      (v z)⁻¹ * T₀ x * v (ofs z (offP (hS S) x)) * (T₀ x)⁻¹ = T x * (T₀ x)⁻¹ := by
    let w := ofs z (offP (hS S) x)
    have hChild : v w = g w * F.2 w := hx x
    have hTransport : blockTransport t (averaged S W j) z (hS S) x =
        F.2 z * T x * (F.2 w)⁻¹ := by
      have he := hCov.2 x
      rw [← averaged_eq_gauge_factorDataWith S t log U₀ W j hj.le] at he
      exact he
    have hG : g w = (T₀ x)⁻¹ * g z * blockTransport t (averaged S W j) z (hS S) x :=
      axialGauge_chainRecursion_of_covariant S t U₀ W u hj y x hCov.1 (hAx x)
    change (v z)⁻¹ * T₀ x * v w * (T₀ x)⁻¹ = _
    rw [hc, hChild, hG, hTransport]
    group
  change v z * expMeanLogWith S log (fun x => (v z)⁻¹ * T₀ x *
      v (ofs z (offP (hS S) x)) * (T₀ x)⁻¹) =
    g z * (F.2 z * admissibleStepFactorWith S t log U₀ j F.1 y)
  rw [funext hRatio, hc, mul_assoc]
  rfl

/-- Both the principal and series formulas obey the same averaged
admissibility identity, through the common normalized factors. -/
theorem averagedGaugeWith_eq_siteFactor_onBlock (S : SeqDom) (t : TransportRule)
    (log : GLN → Mat) (U₀ W : Cfg[S]) (u : Fine[S] → GLN) (p : BPt S)
    (hAx : InAxialGauge S t U₀ (W.gauge u))
    (hCov : ∀ j < p.val.1, ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
      AdmissibleTransportCovariantWith S t log U₀ W u j y) :
    averagedGaugeWith S t log U₀ u p.val.1 (crd S p.val.1 p.val.2) =
      u (liftSite[S] p.val.1 (crd S p.val.1 p.val.2)) *
        (admissibleFactorDataWith S t log U₀ W p.val.1).2 (crd S p.val.1 p.val.2) := by
  have hLocal (n : ℕ) (hn : n ≤ p.val.1) (z : Level[S,n])
      (hCell : Δ S.L S.k S.mT n (levelPoint S n z) ⊆ Δ S.L S.k S.mT p.val.1 p.val.2) :
      averagedGaugeWith S t log U₀ u n z =
        u (liftSite[S] n z) * (admissibleFactorDataWith S t log U₀ W n).2 z := by
    induction n with
    | zero => simp [averagedGaugeWith, SFCov.ups, admissibleFactorDataWith]
    | succ j ih =>
      have hlt := Nat.lt_of_succ_le hn
      have hj := hlt.trans_le p.property.1
      have hHere : levelPoint S (j + 1) z ∈ S.Δy p.val := by
        apply S.mem_Δy.mpr
        refine ⟨hCell ?_, SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hj.succ_le _)⟩
        rw [Δ, mem_cell, sub_self, norm_zero]
        exact div_nonneg (Lattices.sp_pos S.Lpos _).le (by norm_num)
      refine averagedGaugeWith_factorData_succ S t log U₀ W u j hj z (hCov j hlt z hHere)
        (hAx p j hlt z hHere) (ih hlt.le _ ?_) (fun x => ih hlt.le _ ?_)
      · have hZero : AxialReference.InM (hS S) (0 : Fin 4 → ℤ) := fun ν => by simp
        simpa only [ofs_zero] using (child_cell_subset S hj z 0 hZero).trans hCell
      · exact (child_cell_subset S hj z (offP (hS S) x) (offP_inM (hS S) x)).trans hCell
  apply hLocal p.val.1 le_rfl
  rw [levelPoint_crd S p.property.1 p.property.2.1.2]

private lemma blockRepresentativeWith_at_fine_embedding
    (S : SeqDom) (t : TransportRule) (log : GLN → Mat) (U₀ W : Cfg[S])
    (p : BPt S) {j : ℕ} (hj : j ≤ p.val.1) (y : Level[S,j]) :
    admissibleBlockRepresentativeWith S t log U₀ W p 0 (liftSite[S] j y) =
      admissibleBlockRepresentativeWith S t log U₀ W p j y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hlt := Nat.lt_of_succ_le hj
    have hjk := hlt.trans_le p.property.1
    have hp : parent S j (embedSite[S] j y) = y := by
      have hd : InM (hS S) (0 : Fin 4 → ℤ) := fun ν => by simp
      simpa only [ofs_zero] using parent_of_child S hjk y 0 hd
    have hc : parentCoordinate S j (embedSite[S] j y) = ctr (hS S) := by
      simpa only [offP_ctr, ofs_zero] using parentCoordinate_child S hjk y (ctr (hS S))
    simp only [SFCov.ups]
    rw [ih hlt.le]
    simp only [admissibleBlockRepresentativeWith]
    rw [Axial.rep_of_lt hlt]
    simp only [transportFromParent, hp, hc, blockTransport_at_centre, _root_.inv_one, one_mul, mul_one]

theorem admissibleTransformationWith_on_block
    (S : SeqDom) (t : TransportRule) (log : GLN → Mat) (U₀ W : Cfg[S])
    (p : BPt S) {j : ℕ} (hj : j ≤ p.val.1) (y : Level[S,j])
    (hy : levelPoint S j y ∈ S.Δy p.val) :
    admissibleTransformationWith S t log U₀ W (liftSite[S] j y) =
      admissibleBlockRepresentativeWith S t log U₀ W p j y := by
  have hmem : S.ef (liftSite[S] j y) ∈ S.Δy p.val := by
    change levelPoint S 0 (liftSite[S] j y) ∈ _
    rwa [levelPoint_ups S (hj.trans p.property.1)]
  rw [admissibleTransformationWith, determiningBlockOfFine_eq S _ _ hmem]
  exact blockRepresentativeWith_at_fine_embedding S t log U₀ W p hj y

/-- The top value is the inverse of the accumulated factor for the
chosen logarithm, in particular for the principal logarithm. -/
theorem admissibleTransformationWith_top (S : SeqDom) (t : TransportRule)
    (log : GLN → Mat) (U₀ W : Cfg[S]) (p : BPt S) :
    admissibleTransformationWith S t log U₀ W (liftSite[S] p.val.1 (crd S p.val.1 p.val.2)) =
      ((admissibleFactorDataWith S t log U₀ W p.val.1).2 (crd S p.val.1 p.val.2))⁻¹ := by
  rw [admissibleTransformationWith_on_block S t log U₀ W p le_rfl _ (determining_centre_mem S p),
    admissibleBlockRepresentativeWith, Axial.rep_of_ge (le_refl p.val.1)]

/-- The fine transformation with the chosen site-factor logarithm
obeys the chain formula. -/
theorem admissibleTransformationWith_chainRecursion (S : SeqDom) (t : TransportRule)
    (log : GLN → Mat) (U₀ W : Cfg[S]) (p : BPt S) {j : ℕ} (hj : j < p.val.1)
    (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) (x : Pts (hS S)) :
    let u := admissibleTransformationWith S t log U₀ W
    let z := embedSite[S] j y
    u (liftSite[S] j (ofs z (offP (hS S) x))) =
      (blockTransport t (averaged S U₀ j) z (hS S) x)⁻¹ * u (liftSite[S] (j + 1) y) *
        blockTransport t (averaged S W j) z (hS S) x := by
  intro u z
  have hjk := hj.trans_le p.property.1
  let w := ofs z (offP (hS S) x)
  have hw : levelPoint S j w ∈ S.Δy p.val :=
    S.mem_Δy.mpr ⟨(block_contains_cell S p hj.succ_le y hy)
      (child_mem_parent_cell S hjk y _ (offP_inM _ _)),
      SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hjk.le _)⟩
  have hChild := admissibleTransformationWith_on_block S t log U₀ W p hj.le w hw
  have hParent := admissibleTransformationWith_on_block S t log U₀ W p hj.succ_le y hy
  change u (liftSite[S] j w) = _ at hChild
  change u (liftSite[S] (j + 1) y) = _ at hParent
  rw [hChild, hParent]
  simp only [admissibleBlockRepresentativeWith]
  rw [Axial.rep_of_lt hj]
  simp only [transportFromParent, show parent S j w = y from parent_of_child S hjk y _ (offP_inM _ _),
    show parentCoordinate S j w = x from parentCoordinate_child S hjk y x]
  rfl

def AdmissibleTransformationCovariantWith (S : SeqDom) (t : TransportRule) (log : GLN → Mat)
    (U₀ W : Cfg[S]) (u : Fine[S] → GLN) : Prop :=
  ∀ (p : BPt S) j, j < p.val.1 → ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
    AdmissibleTransportCovariantWith S t log U₀ W u j y

private theorem admissibleTransformationWith_axial
    (S : SeqDom) (t : TransportRule) (log : GLN → Mat) (U₀ W : Cfg[S])
    (hCov : AdmissibleTransformationCovariantWith S t log U₀ W
      (admissibleTransformationWith S t log U₀ W)) :
    InAxialGauge S t U₀ (W.gauge (admissibleTransformationWith S t log U₀ W)) := by
  intro p j hj y hy x
  have hjk := hj.trans_le p.property.1
  let u := admissibleTransformationWith S t log U₀ W
  let z := embedSite[S] j y
  let w := ofs z (offP (hS S) x)
  have hw : levelPoint S j w ∈ S.Δy p.val :=
    S.mem_Δy.mpr ⟨(block_contains_cell S p hj.succ_le y hy)
      (child_mem_parent_cell S hjk y _ (offP_inM _ _)),
      SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hjk.le _)⟩
  have huY := admissibleTransformationWith_on_block S t log U₀ W p hj.succ_le y hy
  have huW := admissibleTransformationWith_on_block S t log U₀ W p hj.le w hw
  have hEq : averaged S (W.gauge u) j = (averaged S W j).gauge (u ∘ liftSite[S] j) :=
    SFCov.Mpow_gauge _ _ _ W u j hjk.le
  change blockTransport t (averaged S (W.gauge u) j) z (hS S) x =
    blockTransport t (averaged S U₀ j) z (hS S) x
  rw [hEq, (hCov p j hj y hy).1 x]
  change u (liftSite[S] (j + 1) y) * blockTransport t (averaged S W j) z (hS S) x *
    (u (liftSite[S] j w))⁻¹ = _
  change u (liftSite[S] (j + 1) y) = _ at huY
  change u (liftSite[S] j w) = _ at huW
  rw [huY, huW]
  have h := Axial.rep_axial (p := parent S)
    (top := fun _ _ => ((admissibleFactorDataWith S t log U₀ W p.val.1).2 (crd S p.val.1 p.val.2))⁻¹)
    (a := transportFromParent S t U₀) (b := transportFromParent S t W) hj w
  simp only [transportFromParent, show parent S j w = y from parent_of_child S hjk y _ (offP_inM _ _),
    show parentCoordinate S j w = x from parentCoordinate_child S hjk y x] at h
  exact h

theorem admissibleTransformationWith_spec_of_covariant
    (S : SeqDom) (t : TransportRule) (log : GLN → Mat) (U₀ W : Cfg[S])
    (hCov : AdmissibleTransformationCovariantWith S t log U₀ W
      (admissibleTransformationWith S t log U₀ W)) :
    InAxialGauge S t U₀ (W.gauge (admissibleTransformationWith S t log U₀ W)) ∧
      AdmissibleWith S t log U₀ (admissibleTransformationWith S t log U₀ W) := by
  have hAx := admissibleTransformationWith_axial S t log U₀ W hCov
  refine ⟨hAx, fun p => ?_⟩
  rw [averagedGaugeWith_eq_siteFactor_onBlock S t log U₀ W _ p hAx (hCov p),
    admissibleTransformationWith_top S t log U₀ W p, inv_mul_cancel]

theorem admissibleTransformationWith_unique_of_covariant
    (S : SeqDom) (t : TransportRule) (log : GLN → Mat) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) (hAx : InAxialGauge S t U₀ (W.gauge u))
    (hAd : AdmissibleWith S t log U₀ u)
    (hCov : AdmissibleTransformationCovariantWith S t log U₀ W u) :
    u = admissibleTransformationWith S t log U₀ W := by
  funext x
  let p := determiningBlockOfFine S x
  have ht := averagedGaugeWith_eq_siteFactor_onBlock S t log U₀ W u p hAx (hCov p)
  rw [hAd p] at ht
  have hTop := eq_inv_of_mul_eq_one_left ht.symm
  let P := fun j => ∀ y : Level[S,j], levelPoint S j y ∈ S.Δy p.val →
    u (liftSite[S] j y) = admissibleBlockRepresentativeWith S t log U₀ W p j y
  have hRep : P 0 := by
    refine Nat.decreasingInduction' (motive := P) ?_ (Nat.zero_le p.val.1) ?_
    · intro j hj _ ih y hy
      have hjk := hj.trans_le p.property.1
      let z := parent S j y
      let w := parentCoordinate S j y
      have hz := parent_mem_determining_block S p hj y hy
      have hRec := axialGauge_chainRecursion_of_covariant S t U₀ W u hjk z w
        (hCov p j hj z hz).1 (hAx p j hj z hz w)
      rw [← parentCoordinate_eq_ofs S hjk y, ih z hz] at hRec
      refine hRec.trans ?_
      symm
      unfold admissibleBlockRepresentativeWith
      rw [Axial.rep_of_lt hj]
      rfl
    · intro y hy
      obtain rfl := at_top_eq_centre S p y hy
      refine hTop.trans ?_
      symm
      unfold admissibleBlockRepresentativeWith
      rw [Axial.rep_of_ge (le_refl p.val.1)]
  exact hRep x (mem_determiningBlockOfFine S x)

/-- The four mean transports and the ratios in the principal site
factor lie in their defining domains. -/
def PrincipalAdmissibleTransportCharts (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) (j : ℕ) (y : Level[S,j + 1]) : Prop :=
  let z := embedSite[S] j y
  let h := hS S
  let F := principalAdmissibleFactorData S t U₀ W j
  (match t with
    | .axial => True
    | .mean => MeanTransportChartAt (averaged S U₀ j) z h ∧
      MeanTransportChartAt (averaged S W j) z h ∧ MeanTransportChartAt (averaged S (W.gauge u) j) z h ∧
      MeanTransportChartAt F.1 z h) ∧
    ∀ x : Pts h, spectrum ℂ ((blockTransport t F.1 z h x *
      (blockTransport t (averaged S U₀ j) z h x)⁻¹ : GLN) : Mat) ⊆ Complex.slitPlane

def PrincipalAdmissibleTransformationCharts (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) : Prop :=
  ∀ (p : BPt S) j, j < p.val.1 → ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
    PrincipalAdmissibleTransportCharts S t U₀ W u j y

theorem principalAdmissibleTransformationCovariant_of_charts
    (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S]) (u : Fine[S] → GLN)
    (hChart : PrincipalAdmissibleTransformationCharts S t U₀ W u) :
    AdmissibleTransformationCovariantWith S t slitLog U₀ W u := by
  intro p j hj y hy
  cases t with
  | axial => exact ⟨fun _ => blockTransport_gauge .axial _ _ _ _ _ trivial,
      fun _ => blockTransport_gauge .axial _ _ _ _ _ trivial⟩
  | mean =>
    let z := embedSite[S] j y
    let F := principalAdmissibleFactorData S .mean U₀ W j
    let g := u ∘ liftSite[S] j
    have hjk := hj.trans_le p.property.1
    obtain ⟨_, hW, hMoved, hF⟩ := (hChart p j hj y hy).1
    have he : averaged S (W.gauge u) j = (averaged S W j).gauge g :=
      SFCov.Mpow_gauge _ _ _ W u j hjk.le
    have hMoved' : MeanTransportChartAt ((averaged S W j).gauge g) z (hS S) := he ▸ hMoved
    have hGaugeF : MeanTransportChartAt (F.1.gauge F.2) z (hS S) :=
      averaged_eq_gauge_factorDataWith S .mean slitLog U₀ W j hjk.le ▸ hW
    exact ⟨trans_gauge_on_chart _ _ _ _ hW hMoved', trans_gauge_on_chart _ _ _ _ hF hGaugeF⟩

/-- The site-factor formula for the averaged gauge transformation with
the principal logarithm. -/
theorem principalAveragedGauge_eq_siteFactor (S : SeqDom) (t : TransportRule)
    (U₀ W : Cfg[S]) (u : Fine[S] → GLN) (p : BPt S)
    (hAx : InAxialGauge S t U₀ (W.gauge u))
    (hChart : PrincipalAdmissibleTransformationCharts S t U₀ W u) :
    principalAveragedGauge S t U₀ u p.val.1 (crd S p.val.1 p.val.2) =
      u (liftSite[S] p.val.1 (crd S p.val.1 p.val.2)) *
        (principalAdmissibleFactorData S t U₀ W p.val.1).2 (crd S p.val.1 p.val.2) :=
  averagedGaugeWith_eq_siteFactor_onBlock S t slitLog U₀ W u p hAx
    (principalAdmissibleTransformationCovariant_of_charts S t U₀ W u hChart p)

/-- The unique invertible-matrix transformation on the principal
logarithm charts that satisfies the two defining equations. -/
theorem existsUnique_principalAdmissibleTransformation (S : SeqDom) (t : TransportRule)
    (U₀ W : Cfg[S])
    (hChart : PrincipalAdmissibleTransformationCharts S t U₀ W
      (principalAdmissibleTransformation S t U₀ W)) :
    ∃! u : Fine[S] → GLN, InAxialGauge S t U₀ (W.gauge u) ∧ PrincipalAdmissible S t U₀ u ∧
      PrincipalAdmissibleTransformationCharts S t U₀ W u := by
  obtain ⟨hAx, hAd⟩ := admissibleTransformationWith_spec_of_covariant S t slitLog U₀ W
    (principalAdmissibleTransformationCovariant_of_charts S t U₀ W _ hChart)
  exact ⟨_, ⟨hAx, hAd, hChart⟩, fun u hu =>
    admissibleTransformationWith_unique_of_covariant S t slitLog U₀ W u hu.1 hu.2.1
      (principalAdmissibleTransformationCovariant_of_charts S t U₀ W u hu.2.2)⟩

/-- A Landau representation satisfying principal admissibility uses
the canonical principal transformation of its form. -/
theorem principalAdmissibleTransformation_eq_of_landau_representation
    (S : SeqDom) (t : TransportRule) (U₀ U : Cfg[S]) (A : Forms[S]) (u : Fine[S] → GLN)
    (hMove : U = (AverageHolo.moveC U₀ (PairConcrete.aC S • A)).gauge u)
    (hAxial : InAxialGauge S t U₀ U) (hAdmissible : PrincipalAdmissible S t U₀ u)
    (hCharts : PrincipalAdmissibleTransformationCharts S t U₀
      (AverageHolo.moveC U₀ (PairConcrete.aC S • A)) u) :
    u = principalAdmissibleTransformation S t U₀ (AverageHolo.moveC U₀ (PairConcrete.aC S • A)) :=
  admissibleTransformationWith_unique_of_covariant S t slitLog U₀ _ u
    (hMove ▸ hAxial) hAdmissible (principalAdmissibleTransformationCovariant_of_charts S t U₀ _ u hCharts)

end

end CoreLean.RetainedGauge
