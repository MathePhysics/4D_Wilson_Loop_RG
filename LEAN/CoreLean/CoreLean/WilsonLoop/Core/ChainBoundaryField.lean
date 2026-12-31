module

public import CoreLean.WilsonLoop.Core.BoundaryField
public import CoreLean.WilsonLoop.Core.BoundaryTransport
public import CoreLean.WilsonLoop.Core.BoxPairHolomorphic
public import CoreLean.WilsonLoop.Core.CentredMinimiserGauge
public import CoreLean.WilsonLoop.Core.MinimalSequenceCollar
public import CoreLean.WilsonLoop.Core.StraightAverages

/-!
# Boundary fields of the third configurations

Core, `lem:chain-boundary-fields`(i), (ii). In the axial gauge the two
transports of `eq:covariant-boundary-field` are trivial. The second average
is taken at the minimiser of the mixed data on the smaller support.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.ChainBoundaryField

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {n e R : ℕ} {he : e ≤ S.mT}
  {D : DomainSeq S e he R} {Ω W : Finset (Site S.size)} {hn : n + 1 ≤ S.k}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The complex continuation of `mixedData` in `def:boundary-field`. -/
def mixedAverages (Ω : Finset (Site S.size)) (hn : n + 1 ≤ S.k) (Q : Config N S.size) :
    ComplexData N S :=
  ComplexData.piecewise (fun j hj ↦ S.bondsMeeting j hj Ω)
    (S.complexStraightData (n + 1) hn (S.complexAverage (n + 1) hn Q))
    (S.complexStraightData n (Nat.le_of_succ_le hn) (S.complexAverage n (Nat.le_of_succ_le hn) Q))

private theorem le_of_layer_notMem (htop : D.Ω (n + 1 + 1) = ∅)
    (hsub : D.Ω (n + 1) ⊆ Ω) {j : ℕ} {hj : j ≤ S.k} {d : Fin 4 × Site (S.cellNum j)}
    (hd : d ∈ D.layerBonds j hj) (ho : d ∉ S.bondsMeeting j hj Ω) : j ≤ n := by
  have hj' := DomainSeq.le_of_mem_layerBonds htop hd
  by_contra! h
  obtain rfl : j = n + 1 := by omega
  exact ho (Scales.mem_bondsMeeting.2 (((D.mem_layerBonds.1 hd).1).imp (@hsub _) (@hsub _)))

/-- The mixed data on a layer bond at real arguments coincide with
the data used for the gauge field in `def:boundary-field`(i). -/
theorem mixedAverages_of_real [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (htop : D.Ω (n + 1 + 1) = ∅) (hsub : D.Ω (n + 1) ⊆ Ω)
    {Q : Config N S.size} {V : GField G (S.cellNum n)} {V' : GField G (S.cellNum (n + 1))}
    (hV : S.complexAverage n (Nat.le_of_succ_le hn) Q = V.toConfig)
    (hV' : S.complexAverage (n + 1) hn Q = V'.toConfig)
    {j : ℕ} {hj : j ≤ S.k} {d : Fin 4 × Site (S.cellNum j)} (hd : d ∈ D.layerBonds j hj) :
    mixedAverages Ω hn Q j d.1 d.2 =
      (mixedData S hr Ω n hn V' V).toComplex j d.1 d.2 := by
  rw [mixedAverages, hV, hV', Data.toComplex_apply]
  by_cases ho : d ∈ S.bondsMeeting j hj Ω
  · have hj' := DomainSeq.le_of_mem_layerBonds htop hd
    rw [ComplexData.piecewise_apply_of_mem hj ho, mixedData_of_mem hj ho,
      Scales.complexStraightData_of_le hn hj', (fieldAverage_straightExt S hr hj' hn V').1]
    exact congrFun₂ (Config.toConfig_gridExt (S.cellsOn hj' hn) V').symm d.1 d.2
  · have hj' := le_of_layer_notMem htop hsub hd ho
    rw [ComplexData.piecewise_apply_of_notMem hj ho, mixedData_of_notMem hj ho,
      Scales.complexStraightData_of_le _ hj', (fieldAverage_straightExt S hr hj' _ V).1]
    exact congrFun₂ (Config.toConfig_gridExt (S.cellsOn hj' (Nat.le_of_succ_le hn)) V).symm d.1 d.2

/-- Away from the collar the layer is unchanged. The two cases are
the layers of orders `n+1` and `n` of the original sequence. -/
theorem mixedAverages_off_collar {Q : Config N S.size} {i : ℕ} {hi : i ≤ S.k}
    {d : Fin 4 × Site (S.cellNum i)}
    (hd : (i = n + 1 ∧ d ∈ S.bondsMeeting i hi Ω) ∨
      (i = n ∧ d ∉ S.bondsMeeting i hi Ω)) :
    mixedAverages Ω hn Q i d.1 d.2 = S.complexAverages Q i d.1 d.2 := by
  rw [mixedAverages,Scales.complexAverages_of_le Q hi]
  rcases hd with ⟨rfl,hm⟩ | ⟨rfl,hm⟩
  · rw [ComplexData.piecewise_apply_of_mem hi hm, Scales.complexStraightData_self]
  · rw [ComplexData.piecewise_apply_of_notMem hi hm, Scales.complexStraightData_self]

private theorem straight_gauge_eq {Q : Config N S.size} {i : ℕ} {hi : i ≤ S.k}
    {d : Fin 4 × Site (S.cellNum i)} {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : i ≤ n) (hn : n ≤ S.k)
    (hw : ∀ x ∈ [(S.cells i hi).centre d.2, (S.cells i hi).centre (d.2 + unit _ d.1)],
      w ((S.cells n hn).centre ((S.cells n hn).cubeOf x)) = w x) :
    S.complexStraightData n hn (S.complexAverage n hn (Q.gauge w)) i d.1 d.2 =
      ((S.complexStraightData n hn (S.complexAverage n hn Q) i).gauge
        fun y ↦ w ((S.cells i hi).centre y)) d.1 d.2 := by
  rw [Scales.complexAverage_gauge, Scales.complexStraightData_of_le hn h,
    Scales.complexStraightData_of_le hn h, Config.gauge]
  have h₁ := hw ((S.cells i hi).centre d.2) (by simp)
  have h₂ := hw ((S.cells i hi).centre (d.2 + unit _ d.1)) (by simp)
  have hc (y : Site (S.cellNum i)) := congrArg (fun z ↦ w ((S.cells n hn).centre z))
    (Scales.cubeOf_cellsOn_eq_cubeOf_centre h hn y)
  have h₁' := (hc d.2).trans h₁
  have h₂' := (hc (d.2 + unit _ d.1)).trans h₂
  simp only [Config.gridExt, Config.gauge]
  split_ifs with heq
  · erw [mul_one,← h₁',← h₂',heq,mul_inv_cancel]
  · erw [← ((S.cellsOn h hn).cubeOf_add_unit d.2 d.1).resolve_left (Ne.symm heq),h₁',h₂']
    rfl

/-- The mixed data transform at the ends of a layer bond if the gauge
has the same value there as at the centres used in the straight extension
(`lem:chain-transport`(iii)). -/
theorem mixedAverages_gauge {Q : Config N S.size} {i : ℕ} {hi : i ≤ S.k}
    {d : Fin 4 × Site (S.cellNum i)} {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (htop : D.Ω (n + 1 + 1) = ∅) (hsub : D.Ω (n + 1) ⊆ Ω) (hd : d ∈ D.layerBonds i hi)
    (hw : ∀ j (hj : j ≤ S.k), j = (if d ∈ S.bondsMeeting i hi Ω then n + 1 else n) →
      ∀ x ∈ [(S.cells i hi).centre d.2, (S.cells i hi).centre (d.2 + unit _ d.1)],
        w ((S.cells j hj).centre ((S.cells j hj).cubeOf x)) = w x) :
    mixedAverages Ω hn (Q.gauge w) i d.1 d.2 = (mixedAverages Ω hn Q).gauge w i d.1 d.2 := by
  rw [ComplexData.gauge_apply_of_le _ _ hi,Config.gauge,mixedAverages,mixedAverages]
  by_cases hm : d ∈ S.bondsMeeting i hi Ω
  · rw [ComplexData.piecewise_apply_of_mem hi hm, ComplexData.piecewise_apply_of_mem hi hm]
    exact straight_gauge_eq (DomainSeq.le_of_mem_layerBonds htop hd) hn
      (hw _ hn (ite_eq_left hm).symm)
  · rw [ComplexData.piecewise_apply_of_notMem hi hm, ComplexData.piecewise_apply_of_notMem hi hm]
    exact straight_gauge_eq (le_of_layer_notMem htop hsub hd hm) (Nat.le_of_succ_le hn)
      (hw _ _ (ite_eq_right hm).symm)

variable [NeZero N] [NeZero R] {hG : G.LieInput} {Z : MinimiserCentre G S}

/-- The axial value of `eq:covariant-boundary-field`, with the data of the
localised minimiser explicit. In `lem:chain-boundary-fields` use
`V = mixedAverages Ω hn Q`. -/
def localBoundary (D : DomainSeq S e he R) (hG : G.LieInput) (W : Finset (Site S.size))
    (Z : MinimiserCentre G S) (V : ComplexData N S) (Q : Config N S.size)
    (hi : n ≤ S.k) (b : Fin 4 × Site (S.cellNum n)) : Matrix (Fin N) (Fin N) ℂ :=
  boundaryValue 1 1 (S.complexAverage n hi Q b.1 b.2)
    (S.complexAverage n hi (D.centredMinimiser hG W Z V) b.1 b.2)

/-- Holomorphy of the boundary field in the configuration, including the
dependence of the smaller minimiser on both sets of averages. -/
theorem analyticAt_localBoundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : E → Config N S.size} {x : E} {a : ℝ} {b : Fin 4 × Site (S.cellNum n)}
    (htop : D.Ω (n + 1 + 1) = ∅) (hsub : D.Ω (n + 1) ⊆ Ω) (hW : D.Ω 1 ⊆ W)
    (h₀ : (S.cells n (Nat.le_of_succ_le hn)).IsUnion W)
    (h₁ : (S.cells (n + 1) hn).IsUnion W)
    (hb : S.bondCells (Nat.le_of_succ_le hn) b ⊆ W)
    (hQ : ∀ d ∈ bondsIn W, AnalyticAt ℂ (fun z ↦ (Q z d.1 d.2 : Matrix (Fin N) (Fin N) ℂ)) x)
    (hA : ∀ i (hi : i ≤ S.k), (i = n ∨ i = n + 1) → ∀ d ∈ S.bondsWithin i hi W,
      S.bondCells hi d ⊆ W ∧ S.IsAverageDefined i hi (Q x) d)
    (hd : D.IsCentredMinimiserDefined hG W a Z (mixedAverages Ω hn (Q x)))
    (hP : S.IsAverageDefined n (Nat.le_of_succ_le hn)
      (D.centredMinimiser hG W Z (mixedAverages Ω hn (Q x))) b)
    (hnear : ‖(↑(S.complexAverage n (Nat.le_of_succ_le hn) (Q x) b.1 b.2 *
      (S.complexAverage n (Nat.le_of_succ_le hn)
        (D.centredMinimiser hG W Z (mixedAverages Ω hn (Q x))) b.1 b.2)⁻¹) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1) :
    AnalyticAt ℂ (fun z ↦ localBoundary D hG W Z (mixedAverages Ω hn (Q z))
      (Q z) (Nat.le_of_succ_le hn) b) x := by
  let hi := Nat.le_of_succ_le hn
  let V := fun z ↦ mixedAverages Ω hn (Q z)
  let P := fun z ↦ D.centredMinimiser hG W Z (V z)
  have hq (i : ℕ) (hi : i ≤ S.k) (h : i = n ∨ i = n + 1) (d)
      (hd : d ∈ S.bondsWithin i hi W) :
      AnalyticAt ℂ (fun z ↦ (S.complexAverage i hi (Q z) d.1 d.2 : Mat)) x :=
    Scales.IsAverageDefined.analyticAt (U := Q) (hA i hi h d hd).2 fun f hf ↦
      hQ f (bondsIn_mono (hA i hi h d hd).1 hf)
  have hv (j) (hj : j ≤ S.k) (d) (hd : d ∈ D.layerBonds j hj)
      (hdW : d ∈ S.bondsWithin j hj W) :
      AnalyticAt ℂ (fun z ↦ (V z j d.1 d.2 : Mat)) x := by
    by_cases ho : d ∈ S.bondsMeeting j hj Ω
    · simp only [V,mixedAverages,ComplexData.piecewise_apply_of_mem
        (B := fun i hi ↦ S.bondsMeeting i hi Ω) (b := d) hj ho]
      exact Scales.analyticAt_complexStraightData_of_mem_bondsWithin hn h₁
        (V := fun z ↦ S.complexAverage (n + 1) hn (Q z))
        (hq _ hn (.inr rfl)) (DomainSeq.le_of_mem_layerBonds htop hd) hdW
    · simp only [V,mixedAverages,ComplexData.piecewise_apply_of_notMem
        (B := fun i hi ↦ S.bondsMeeting i hi Ω) (b := d) hj ho]
      exact Scales.analyticAt_complexStraightData_of_mem_bondsWithin hi h₀
        (V := fun z ↦ S.complexAverage n hi (Q z))
        (hq _ hi (.inl rfl)) (le_of_layer_notMem htop hsub hd ho) hdW
  have hp : AnalyticAt ℂ (fun z ↦ (S.complexAverage n hi (P z) b.1 b.2 : Mat)) x := by
    refine Scales.IsAverageDefined.analyticAt (U := P) hP fun d hd' ↦ ?_
    exact DomainSeq.IsComplexAxialMinimiserDefined.analyticAt
      (V := fun z ↦ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W)
        (V z) Z.data.toComplex).toLayer D)
      hd hW (DomainSeq.analyticAt_toLayer_piecewise hv) (bondsIn_mono hb hd')
  have hb' : b ∈ S.bondsWithin n hi W := Scales.mem_bondsWithin.2
    ⟨hb (S.centre_mem_bondCells_left hi b), hb (S.centre_mem_bondCells_right hi b)⟩
  have hprod := (hq n hi (.inl rfl) b hb').fun_mul hp.val_units_inv
  simp only [localBoundary,boundaryValue_one_one,Average.logU,Units.val_mul]
  exact ((analyticOnNhd_LogM _ hnear).comp_of_eq hprod rfl).const_smul (c := -Complex.I)

/-- The real slice of the logarithm in `lem:chain-boundary-fields`(i). -/
theorem localBoundary_mem_lie {r : ℝ} (hr : G.IsLogRadius r) {V : ComplexData N S}
    {Q : Config N S.size} {hi : n ≤ S.k} {b : Fin 4 × Site (S.cellNum n)}
    (hQ : S.complexAverage n hi Q b.1 b.2 ∈ G.carrier)
    (hP : S.complexAverage n hi (D.centredMinimiser hG W Z V) b.1 b.2 ∈ G.carrier)
    (hnear : ‖(↑(S.complexAverage n hi Q b.1 b.2 *
      (S.complexAverage n hi (D.centredMinimiser hG W Z V) b.1 b.2)⁻¹) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r) :
    localBoundary D hG W Z V Q hi b ∈ G.lie := by
  rw [localBoundary,boundaryValue_one_one,Average.logU,← Complex.inv_I,← one_div]
  exact hr.smul_logM_mem_lie (G.carrier.mul_mem hQ (G.carrier.inv_mem hP)) hnear

/-- Complex covariance of the axial boundary field, `lem:chain-boundary-fields`(ii).
The equality for the smaller minimisers on the support is the last conclusion
of `HasSupportMovedMinimiser.exists_centredMinimiser_gauge_eq`. -/
theorem localBoundary_gauge {V V' : ComplexData N S} {Q : Config N S.size}
    {Z' : MinimiserCentre G S} {hi : n ≤ S.k} {b : Fin 4 × Site (S.cellNum n)}
    (hb : S.bondCells hi b ⊆ W) {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hw : EqOnBondsIn W (D.centredMinimiser hG W Z' V')
      ((D.centredMinimiser hG W Z V).gauge w)) :
    localBoundary D hG W Z' V' (Q.gauge w) hi b =
      Ad (w ((S.cells n hi).centre b.2)) (localBoundary D hG W Z V Q hi b) := by
  have he : EqOnBondsIn (S.bondCells hi b) (D.centredMinimiser hG W Z' V')
      ((D.centredMinimiser hG W Z V).gauge w) := fun d hd ↦ hw d (bondsIn_mono hb hd)
  rw [localBoundary,localBoundary,Scales.complexAverage_congr he,
    Scales.complexAverage_gauge,Scales.complexAverage_gauge,Config.gauge,Config.gauge]
  let u := w ((S.cells n hi).centre b.2)
  let v := w ((S.cells n hi).centre (b.2 + unit _ b.1))
  simpa only [u,v,mul_one,mul_inv_cancel] using! boundaryValue_gauge 1 1
    (S.complexAverage n hi Q b.1 b.2)
    (S.complexAverage n hi (D.centredMinimiser hG W Z V) b.1 b.2) u v u v

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- Covariance in the polydisc of the smaller minimiser. The complex
gauge is the product of an exponential and a real gauge, continued
constantly on the determining blocks, as in `lem:chain-boundary-fields`(ii). -/
theorem exists_localBoundary_gauge [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ {S : Scales}, 2 ≤ S.mT →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R},
      K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂)
      {ε : ℝ}, 0 ≤ ε → ε ≤ c →
      ∀ {V₀ : Data G S} {Z Z' : MinimiserCentre G S} {h₀ : Site S.size → G.carrier},
      IsRegularData hr D W.sites V₀ ε → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z →
      D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε (V₀.gauge (D.cellGauge h₀)) Z' →
      ∀ {η : ℝ}, 0 ≤ η → 6 * η ≤ ε → ∀ {V : ComplexData N S}
      {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites)
        (V₀.toComplex i) η (V i)) →
      (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) →
      ∀ {n : ℕ} (hi : n ≤ S.k) {b : Fin 4 × Site (S.cellNum n)}, S.bondCells hi b ⊆ W.sites →
      ∀ Q : Config N S.size,
      let w := D.cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)
      localBoundary D hG W.sites Z' (V.gauge w) (Q.gauge w) hi b =
        Ad (w ((S.cells n hi).centre b.2)) (localBoundary D hG W.sites Z V Q hi b) := by
  obtain ⟨c,ϱ,hc,H⟩ := hS.exists_centredMinimiser_gauge_eq hK
  refine ⟨c,ϱ,hc,?_⟩
  intro S hmT e he R _ D hD hϱ hM hR heM₁ W ε hε hec V₀ Z Z' h₀ hV₀ hZ hZ' η hη hηε
    V g hV hg n hi b hb Q w
  exact localBoundary_gauge hb
    (H hmT hD hϱ hM hR W hε hec hV₀ hZ hZ' hη hηε hV hg).2.2

end CoreLean.WilsonLoop.ChainBoundaryField

end
