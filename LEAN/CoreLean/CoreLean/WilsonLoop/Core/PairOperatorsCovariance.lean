module

public import CoreLean.RetainedVariationalProblem
public import CoreLean.WilsonLoop.Core.GaugeActionEquiv
public import CoreLean.WilsonLoop.Core.PairOperatorsTransport
public import CoreLean.WilsonLoop.Core.SequenceAveragesCovariance

/-!
# Gauge covariance of the operators of a pair: `thm:propagators`(iii) for `def:landau-operators`

The operators of a pair of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:landau-operators`) are built from the configuration `U` and the current `J` of the pair, the
averages `Q'`, `Q` and the part `𝖢^{(2)}` of the second order of the remainder, by compositions,
the symmetric operators of bilinear forms and compressed inverses.  The proof of
`thm:unit-lattice`(iv) reads: "by `thm:propagators`(iii) and the definitions, the operators `G'`,
`R`, `G`, `Δ'_π`, `Δ^{(2)}`, `G_1`, `H_1` and `(Q G_1 Q^*)^{-1}` at the transformed pair are the
conjugates of those at the pair".  This file proves that, for a gauge transformation `u` with
values in the stabiliser of `𝔤^c` at which the three averages are covariant
(`Data.AveragesCovariant`), which is the case at a pair whose transports read by the operators are
means, for averages whose domain and logarithm are invariant, respectively covariant, under the
conjugations by the values of `u` (`Data.HasMeanTransports.averagesCovariant`,
`Core/SequenceAveragesCovariance.lean`).  The algebra is that of `Core/PairOperatorsTransport.lean`:
the gauge action is a `Data.Transport` from the pair to the transformed pair
(`Data.AveragesCovariant.transport`), and the covariance of each operator is the corresponding
statement for transports.

## Main definitions

* `CoreLean.PairConcrete.Data.gauge d u`: the pair `(U^u, Ad_u J)` of a pair `d = (U, J)`.
* `CoreLean.PairConcrete.Data.AveragesCovariant d u`: `Q'`, `Q` and `𝖢^{(2)}` at the transformed
  pair are the conjugates of those at the pair.

## Main statements

* `CoreLean.PairConcrete.Data.averagesCovariant_iff_averagesTransport`: the covariance of the
  averages is their transport along the gauge action.
* `CoreLean.PairConcrete.Data.AveragesCovariant.transport`: the gauge action intertwines the inputs
  of the operators of the pair and of the transformed pair (`Data.Transport`).
* `CoreLean.PairConcrete.Data.AveragesCovariant.lamL_gauge`, `gaugeDefect_gauge`,
  `DeltaPi_gauge`, `Gpi_gauge`, `Hpi_gauge`, `Delta2_gauge`, `Pcal_gauge`, `PcalT_gauge`,
  `Delta2pi_gauge`, `G1_gauge`, `H1_gauge`, `blockFormInverse_gauge`, `blockOperator_gauge`:
  `thm:propagators`(iii) for the operators of `def:landau-operators`.
* `CoreLean.PairConcrete.Data.H1_gauge`, `Data.blockOperator_gauge`: `H_1` and
  `(Q G_1 Q^*)^{-1} - 𝖺` at the transformed pair are the conjugates of those at the pair, at a pair
  with mean transports, for averages invariant under the conjugations by `G` and `u` with values
  in `G`.

## Implementation notes

* **Two subgroups.**  The compressions `Π₀`, `Π₁`, `π` commute with `Ad_U` for `U` in the
  stabiliser `G.lieCStabilizer` of `𝔤^c`, which contains `G` and `G^c`; the averages are
  covariant under the conjugations which preserve their domain and logarithm.  The covariance of
  the operators is stated for the first, from the covariance of the averages
  (`Data.AveragesCovariant`), which isolates the only analytic input.
* **The conventions** are upstream's: on the `0`-forms `Ad_u λ` is written `fun x ↦ Ad (u x) (λ x)`
  (`SFCov.Gp_gauge_of`), on the `1`-forms `AdF1 u`, on the functions on the bonds of the layers
  `fun c ↦ Ad (SFCov.uC S u c) (μ c)`, the operator `SFCov.AdLFun (SFCov.uC S u)`.  The
  equivalences of the transport, `SFCov.AdLFunLE` and `SFCov.AdL1LE`
  (`Core/GaugeActionEquiv.lean`), apply definitionally to these, so the statements `*_gauge` keep
  upstream's form and are proved by the statements `Data.Transport.*_map`.
* **Pointwise covariance of the averages.**  `Data.AveragesCovariant` keeps the pointwise form of
  the hypotheses of upstream's `SFCov.*_gauge_of`; it is equivalent to the transport of the averages
  (`Data.averagesCovariant_iff_averagesTransport`).
* **Uncompressed operators.**  Under a gauge transformation the Hessian, `Δ_𝖺` and the gauge
  defect are covariant before compression and symmetrisation (`DA_gauge`, `gaugeDefect_gauge`,
  `betaPi_gauge`), which `Data.Transport` does not ask for.

## References

* Core, `def:landau-operators`, `thm:propagators`(iii), `eq:gauge-defect`, the proof of
  `thm:unit-lattice`(iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices SequenceIndex SequenceAverages SequenceOperators CompressedInverse ConcretePairing

namespace PairConcrete

/-! ### The gauge defect -/

section GaugeDefect

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- The bilinear map of the gauge defect is covariant: `X_{U^u}(Ad_u λ, Ad_u B) = Ad_u X_U(λ, B)`
(`eq:gauge-defect`). -/
theorem defect1_gauge (U : Config N n) (u : Site n → GLN) (l : Form0 N n) (B : Form1 N n) :
    defect1 (U.gauge u) (fun x ↦ Ad (u x) (l x)) (AdF1 u B) = AdF1 u (defect1 U l B) := by
  funext μ x
  simp only [defect1, LinearMap.mk₂_apply, AdF1, Config.gauge, Ad_gauge, SFCov.brk_Ad, Ad_sub,
    Ad_smul]

/-- The bilinear map `(λ, λ') ↦ -i[λ(b_-), (Dλ')(b)]` is covariant. -/
theorem defect3_gauge (a : ℂ) (U : Config N n) (u : Site n → GLN) (l l' : Form0 N n) :
    defect3 a (U.gauge u) (fun x ↦ Ad (u x) (l x)) (fun x ↦ Ad (u x) (l' x)) =
      AdF1 u (defect3 a U l l') := by
  have hD : D0 a (U.gauge u) (fun x ↦ Ad (u x) (l' x)) = AdF1 u (D0 a U l') := D0_gauge _ U u l'
  funext μ x
  simp only [defect3, LinearMap.mk₂_apply, hD, AdF1, SFCov.brk_Ad, Ad_neg, Ad_smul]

end GaugeDefect

/-! ### The transformed pair and the covariance of its averages -/

variable {S : SeqDom}

/-- **The transformed pair** (Core, `thm:unit-lattice`(iv): "a gauge transformation `u` of
`T^{(0)}` [...] applied to the pair"): `(U^u, Ad_u J)`, with the same averages, constant `𝖺` and
Dirichlet domain. -/
@[simps -fullyApplied]
def Data.gauge (d : Data S N) (u : Site (SequenceAverages.N0 S) → GLN) : Data S N :=
  { d with U := d.U.gauge u, J := AdF1 u d.J }

/-- **The averages of a pair are covariant under a gauge transformation** (Core,
`thm:propagators`(iii) for `Q'` and `Q`, and the covariance of `𝖢^{(2)}`): `Q'`, `Q` and `𝖢^{(2)}`
at the transformed pair `(U^u, Ad_u J)` are the conjugates of those at the pair by the values of
`u` at the points of `𝐁`, the sites and the bonds of the layers.  These are the only inputs of the
covariance of the operators of `def:landau-operators` beyond the algebra of their definitions. -/
structure Data.AveragesCovariant (d : Data S N) (u : Site (SequenceAverages.N0 S) → GLN) :
    Prop where
  /-- `Q'(U^u) Ad_u λ = Ad_{u_𝐁} Q'(U) λ`. -/
  qpseq : ∀ lam y, Qpseq S d.inN d.log (d.U.gauge u) (fun z ↦ Ad (u z) (lam z)) y =
    Ad (SFCov.uB S u y) (Qpseq S d.inN d.log d.U lam y)
  /-- `Q(U^u) Ad_u A = Ad_{u_c} Q(U) A`. -/
  qseq : ∀ A c, Qseq S d.inN d.log (d.U.gauge u) (AdF1 u A) c =
    Ad (SFCov.uC S u c) (Qseq S d.inN d.log d.U A c)
  /-- `𝖢^{(2)}(U^u; Ad_u A₁, Ad_u A₂) = Ad_{u_c} 𝖢^{(2)}(U; A₁, A₂)`. -/
  c2 : ∀ A₁ A₂ c, C2 S d.inN d.log (d.U.gauge u) (AdF1 u A₁) (AdF1 u A₂) c =
    Ad (SFCov.uC S u c) (C2 S d.inN d.log d.U A₁ A₂ c)

/-- **At a pair with mean transports the averages are covariant** under a gauge transformation
with values in a subgroup `H` under whose conjugations the domain and the logarithm of the averages
are invariant, respectively covariant, and bounded on `Ad`. -/
theorem Data.HasMeanTransports.averagesCovariant {d : Data S N} (hd : d.HasMeanTransports)
    {H : Subgroup GLN} (hN : ∀ g ∈ H, ∀ W, d.inN (g * W * g⁻¹) ↔ d.inN W)
    (hlog : ∀ g ∈ H, ∀ W, d.inN W → d.log (g * W * g⁻¹) = Ad g (d.log W))
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ H)
    (hAd : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖) : d.AveragesCovariant u where
  qpseq := SFCov.Qpseq_gauge_of_cone S hN hlog hu hAd hd.layerPoint
  qseq := SFCov.Qseq_gauge_of_cone S hN hlog hu hAd hd.layerBond
  c2 A₁ A₂ _ := C2_gauge S hN hlog hu hAd (hd.layerBond _) A₁ A₂

/-- **At a pair with mean transports the averages are covariant** under a gauge transformation
with values in `G`, for averages whose domain and logarithm are invariant, respectively covariant,
under the conjugations by `G` (those of the Core, `Average.inBall_conj_of_mem`,
`Average.logU_conj`). -/
theorem Data.HasMeanTransports.averagesCovariant_of_mem {d : Data S N} (hd : d.HasMeanTransports)
    {G : GaugeGroup N} (hN : ∀ g ∈ G.carrier, ∀ W, d.inN (g * W * g⁻¹) ↔ d.inN W)
    (hlog : ∀ g ∈ G.carrier, ∀ W, d.inN W → d.log (g * W * g⁻¹) = Ad g (d.log W))
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    d.AveragesCovariant u :=
  hd.averagesCovariant hN hlog hu fun x X ↦ by
    rw [GaugeGroup.opNorm_Ad (hu x)]
    linarith [norm_nonneg X]

/-- **The covariance of the averages is their transport along the gauge action**: `Q'`, `Q` and
`𝖢^{(2)}` are covariant under `u` (`Data.AveragesCovariant`, pointwise, in upstream's
conventions) iff they are intertwined at `d` and `d.gauge u` along `Ad_u` on the `0`-forms and the
`1`-forms and `Ad_{u_𝐁}`, `Ad_{u_c}` on the functions on `𝐁` and on the bonds of the layers
(`Data.AveragesTransport`). -/
theorem Data.averagesCovariant_iff_averagesTransport {d : Data S N}
    {u : Site (SequenceAverages.N0 S) → GLN} :
    d.AveragesCovariant u ↔ d.AveragesTransport (d.gauge u) (SFCov.AdLFunLE u)
      (SFCov.AdL1LE S u) (SFCov.AdLFunLE (SFCov.uB S u))
      (SFCov.AdLFunLE (SFCov.uC S u)) :=
  ⟨fun h ↦ ⟨fun l ↦ funext (h.qpseq l), fun A ↦ funext (h.qseq A),
      fun A₁ A₂ ↦ funext (h.c2 A₁ A₂)⟩,
    fun h ↦ ⟨fun l ↦ congr_fun (h.Qpseq_map l), fun A ↦ congr_fun (h.Qseq_map A),
      fun A₁ A₂ ↦ congr_fun (h.C2_map A₁ A₂)⟩⟩

/-- **The constant `𝖺` of the constraint forms commutes with the gauge transformations.** -/
theorem Data.constraintMul_gauge {d : Data S N} {u : Site (SequenceAverages.N0 S) → GLN}
    (μ : LBond S → Mat) :
    constraintMul S (d.gauge u) (fun c ↦ Ad (SFCov.uC S u c) (μ c)) =
      fun c ↦ Ad (SFCov.uC S u c) (constraintMul S d μ c) :=
  LinearMap.congr_fun (SFCov.mulW_AdLFun _ (SFCov.uC S u)) μ

/-! ### The operators of `def:landau-operators` -/

namespace Data.AveragesCovariant

-- The type of `u` is written out: in a `variable` command, `GLN` would not bind `N`.
variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {d : Data S N}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- `Δ_𝖺` at the transformed pair (upstream's `SFCov.DeltaA_gauge_of`). -/
theorem DA_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer) :
    DA S hG (d.gauge u) * SFCov.AdL1 S u = SFCov.AdL1 S u * DA S hG d :=
  SFCov.DeltaA_gauge_of S hG huG hc.qpseq hc.qseq d.aa d.ΩD (aC_ne S)

/-- **A gauge transformation intertwines the inputs of the operators of a pair and of the
transformed pair** (Core, `thm:propagators`(iii), `eq:gauge-defect`, the proof of
`thm:unit-lattice`(iv)): for `u` with values in the stabiliser of `𝔤^c` at which the averages are
covariant, `Ad_u` on the `0`-forms and the `1`-forms, `Ad_{u_𝐁}` and `Ad_{u_c}` are a
`Data.Transport` from `d` to `d.gauge u`.  The pairings are invariant (`SFCov.wpair_Ad`), the
compressions commute with `Ad_u`, `D`, the gauge defects and the Hessian are covariant (the
latter even before compression), and the weights are scalar. -/
theorem transport (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer) :
    d.Transport hG (d.gauge u) (SFCov.AdLFunLE u) (SFCov.AdL1LE S u)
      (SFCov.AdLFunLE (SFCov.uB S u)) (SFCov.AdLFunLE (SFCov.uC S u)) where
  toAveragesTransport := Data.averagesCovariant_iff_averagesTransport.1 hc
  pairForm0_map := SFCov.wpair_Ad _ u
  pairForm1_map := RetainedVariational.pairForm1_gauge S u
  pairB_map := SFCov.wpair_Ad _ (SFCov.uB S u)
  pairLB_map := SFCov.wpair_Ad _ (SFCov.uC S u)
  piF0_map := LinearMap.congr_fun (SFCov.piF0_AdL0 S hG huG d.ΩD)
  piF1_map := LinearMap.congr_fun (SFCov.piF1_AdL1 S hG huG d.ΩD)
  piB_map := LinearMap.congr_fun (SFCov.piFun_AdLFun hG (v := SFCov.uB S u) fun _ ↦ huG _)
  piL_map := LinearMap.congr_fun (SFCov.piFun_AdLFun hG (v := SFCov.uC S u) fun _ ↦ huG _)
  D0L_map := D0_gauge (aC S) d.U u
  defect1_map := defect1_gauge d.U u
  defect3_map l l' := by
    change defect3 (aC S) (d.U.gauge u) (fun x ↦ Ad (u x) (l x)) (fun x ↦ Ad (u x) (l' x)) +
      defect3 (aC S) (d.U.gauge u) (fun x ↦ Ad (u x) (l' x)) (fun x ↦ Ad (u x) (l x)) = AdF1 u _
    rw [defect3_gauge, defect3_gauge]
    exact (map_add (SFCov.AdL1 S u) _ _).symm
  hess_map A := by
    change piF1 hG d.ΩD (hessOp (aC S) hG (d.U.gauge u) (AdF1 u (piF1 hG d.ΩD A))) =
      AdF1 u (piF1 hG d.ΩD (hessOp (aC S) hG d.U (piF1 hG d.ΩD A)))
    rw [SFCov.hessOp_gauge_of_mem_lieCStabilizer _ hG (aC_ne S) _ d.U u huG]
    exact LinearMap.congr_fun (SFCov.piF1_AdL1 S hG huG d.ΩD) _
  J_eq := rfl
  weightB_map := LinearMap.congr_fun (SFCov.mulW_AdLFun _ (SFCov.uB S u))
  constraintMul_map := Data.constraintMul_gauge

/-- **`λ_A = G'RD^*A` is covariant**: `λ_{Ad_u A}(U^u) = Ad_u λ_A(U)`. -/
theorem lamL_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (A : Form1 N (SequenceAverages.N0 S)) :
    lamL S hG (d.gauge u) (AdF1 u A) = fun x ↦ Ad (u x) (lamL S hG d A x) :=
  (hc.transport hG huG).lamL_map A

/-- **The gauge defect is covariant** (`eq:gauge-defect`):
`X_{U^u}(Ad_u A, Ad_u B) = Ad_u X_U(A, B)`. -/
theorem gaugeDefect_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (A B : Form1 N (SequenceAverages.N0 S)) :
    gaugeDefect S hG (d.gauge u) (AdF1 u A) (AdF1 u B) = AdF1 u (gaugeDefect S hG d A B) := by
  simp only [gaugeDefect, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply]
  rw [lamL_gauge hG hc huG, lamL_gauge hG hc huG, Data.gauge_U, defect1_gauge, defect3_gauge]
  funext μ x
  simp only [Pi.add_apply, AdF1, Ad_add]

/-- **The form `⟨X(A, B), J⟩` of `Δ'_π` is invariant**. -/
theorem betaPi_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (A B : Form1 N (SequenceAverages.N0 S)) :
    betaPi S hG (d.gauge u) (AdF1 u A) (AdF1 u B) = betaPi S hG d A B := by
  simp only [betaPi, LinearMap.compr₂_apply]
  rw [gaugeDefect_gauge hG hc huG, LinearMap.BilinForm.flip_apply,
    LinearMap.BilinForm.flip_apply, Data.gauge_J, RetainedVariational.pairForm1_gauge]

/-- **`Δ'_π` is covariant**: `Δ'_π(U^u, Ad_u J) Ad_u = Ad_u Δ'_π(U, J)`. -/
theorem DeltaPi_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (A : Form1 N (SequenceAverages.N0 S)) :
    DeltaPi S hG (d.gauge u) (AdF1 u A) = AdF1 u (DeltaPi S hG d A) :=
  (hc.transport hG huG).DeltaPi_map A

/-- **`G_π = (Δ_𝖺 - Δ'_π)^{-1}` is covariant**. -/
theorem Gpi_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (A : Form1 N (SequenceAverages.N0 S)) :
    Gpi S hG (d.gauge u) (AdF1 u A) = AdF1 u (Gpi S hG d A) :=
  (hc.transport hG huG).Gpi_map A

omit [NeZero N] in
/-- `Q^*` at the transformed pair (upstream's `SFCov.QseqStar_gauge_of`). -/
theorem QseqStar_gauge (hc : d.AveragesCovariant u) (μ : LBond S → Mat) :
    QseqStar S d.inN d.log (d.U.gauge u) (fun c ↦ Ad (SFCov.uC S u c) (μ c)) =
      AdF1 u (QseqStar S d.inN d.log d.U μ) :=
  SFCov.QseqStar_gauge_of S hc.qseq μ

/-- **`H = G_πQ^*(QG_πQ^*)^{-1}` is covariant**: `H(U^u, Ad_u J) Ad_{u_c} = Ad_u H(U, J)`. -/
theorem Hpi_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (μ : LBond S → Mat) :
    Hpi S hG (d.gauge u) (fun c ↦ Ad (SFCov.uC S u c) (μ c)) = AdF1 u (Hpi S hG d μ) :=
  (hc.transport hG huG).Hpi_map μ

/-- **The form `2⟨H𝖢^{(2)}(A₁, A₂), J⟩` of `Δ^{(2)}` is invariant**. -/
theorem beta2_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (A₁ A₂ : Form1 N (SequenceAverages.N0 S)) :
    beta2 S hG (d.gauge u) (AdF1 u A₁) (AdF1 u A₂) = beta2 S hG d A₁ A₂ :=
  (hc.transport hG huG).beta2_map A₁ A₂

/-- **`Δ^{(2)}` is covariant**: `Δ^{(2)}(U^u, Ad_u J) Ad_u = Ad_u Δ^{(2)}(U, J)`. -/
theorem Delta2_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (A : Form1 N (SequenceAverages.N0 S)) :
    Delta2 S hG (d.gauge u) (AdF1 u A) = AdF1 u (Delta2 S hG d A) :=
  (hc.transport hG huG).Delta2_map A

/-- **`𝒫 = I - DG'RD^*` is covariant**. -/
theorem Pcal_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (A : Form1 N (SequenceAverages.N0 S)) :
    Pcal S hG (d.gauge u) (AdF1 u A) = AdF1 u (Pcal S hG d A) :=
  (hc.transport hG huG).Pcal_map A

/-- **`𝒫^T = I - DRG'D^*` is covariant**. -/
theorem PcalT_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (A : Form1 N (SequenceAverages.N0 S)) :
    PcalT S hG (d.gauge u) (AdF1 u A) = AdF1 u (PcalT S hG d A) :=
  (hc.transport hG huG).PcalT_map A

/-- **`Δ^{(2)}_π = 𝒫^TΔ^{(2)}𝒫` is covariant**. -/
theorem Delta2pi_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (A : Form1 N (SequenceAverages.N0 S)) :
    Delta2pi S hG (d.gauge u) (AdF1 u A) = AdF1 u (Delta2pi S hG d A) := by
  -- As a plain term, the kernel unfolds `Delta2pi` before `AdL1LE` and runs out of recursion depth.
  simpa only [SFCov.AdL1LE_apply] using (hc.transport hG huG).Delta2pi_map A

/-- **`G_1 = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)^{-1}` is covariant** (Core, `thm:propagators`(iii) and the
proof of `thm:unit-lattice`(iv)): `G_1(U^u, Ad_u J) Ad_u = Ad_u G_1(U, J)`. -/
theorem G1_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (A : Form1 N (SequenceAverages.N0 S)) :
    G1 S hG (d.gauge u) (AdF1 u A) = AdF1 u (G1 S hG d A) :=
  (hc.transport hG huG).G1_map A

/-- **`H_1 = G_1Q^*(QG_1Q^*)^{-1}` is covariant** (Core, `thm:propagators`(iii) and the proof of
`thm:unit-lattice`(iv)): `H_1(U^u, Ad_u J) Ad_{u_c} = Ad_u H_1(U, J)`. -/
theorem H1_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (μ : LBond S → Mat) :
    H1 S hG (d.gauge u) (fun c ↦ Ad (SFCov.uC S u c) (μ c)) = AdF1 u (H1 S hG d μ) :=
  (hc.transport hG huG).H1_map μ

/-- **`(QG_1Q^*)^{-1}` is covariant** (Core, `thm:propagators`(iii) and the proof of
`thm:unit-lattice`(iv)): its kernel is conjugated by the values of `u` at the bonds of the
layers. -/
theorem blockFormInverse_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (μ : LBond S → Mat) :
    blockFormInverse hG S (d.gauge u) (fun c ↦ Ad (SFCov.uC S u c) (μ c)) =
      fun c ↦ Ad (SFCov.uC S u c) (blockFormInverse hG S d μ c) :=
  (hc.transport hG huG).blockFormInverse_map μ

/-- **`(QG_1Q^*)^{-1} - 𝖺` is covariant** (Core, `thm:propagators`(iii) and the proof of
`thm:unit-lattice`(iv)): its kernel is conjugated by the values of `u` at the bonds of the
layers. -/
theorem blockOperator_gauge (hc : d.AveragesCovariant u) (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (μ : LBond S → Mat) :
    blockOperator hG S (d.gauge u) (fun c ↦ Ad (SFCov.uC S u c) (μ c)) =
      fun c ↦ Ad (SFCov.uC S u c) (blockOperator hG S d μ c) :=
  (hc.transport hG huG).blockOperator_map μ

end Data.AveragesCovariant

/-! ### At a pair with mean transports -/

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {d : Data S N}

/-- **Covariance of `H_1`** (Core, `def:landau-operators`, `thm:propagators`(iii) and the proof of
`thm:unit-lattice`(iv): "by `thm:propagators`(iii) and the definitions, the operators [...] `G_1`,
`H_1` and `(Q G_1 Q^*)^{-1}` at the transformed pair are the conjugates of those at the pair by the
adjoint action of `u`, at the sites of `T^{(0)}` and at the points of the layers"): at a pair
whose transports read by the operators are means (`Data.HasMeanTransports`), for averages whose
domain and logarithm are invariant, respectively covariant, under the conjugations by `G` (those
of the Core, `Average.inBall_conj_of_mem`, `Average.logU_conj`), and a gauge transformation `u`
with values in `G`, `H_1(U^u, Ad_u J) Ad_{u_c} = Ad_u H_1(U, J)`, `u_c = u(L^{j(c)} c_-)` at the
bonds `c` of the layers (`SFCov.uC`). -/
theorem Data.H1_gauge (hd : d.HasMeanTransports)
    (hN : ∀ g ∈ G.carrier, ∀ W, d.inN (g * W * g⁻¹) ↔ d.inN W)
    (hlog : ∀ g ∈ G.carrier, ∀ W, d.inN W → d.log (g * W * g⁻¹) = Ad g (d.log W))
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.carrier) (μ : LBond S → Mat) :
    H1 S hG (d.gauge u) (fun c ↦ Ad (SFCov.uC S u c) (μ c)) = AdF1 u (H1 S hG d μ) :=
  (hd.averagesCovariant_of_mem hN hlog hu).H1_gauge hG
    (fun x ↦ GaugeGroup.carrier_le_lieCStabilizer (hu x)) μ

/-- **Covariance of `(Q G_1 Q^*)^{-1} - 𝖺`** (Core, `def:landau-operators`,
`thm:propagators`(iii) and the proof of `thm:unit-lattice`(iv), as for `Data.H1_gauge`): under
the same hypotheses, the operator of the first term of `eq:unit-form` at the transformed pair is
the conjugate of that at the pair by `Ad_{u_c}` at the bonds `c` of the layers. -/
theorem Data.blockOperator_gauge (hd : d.HasMeanTransports)
    (hN : ∀ g ∈ G.carrier, ∀ W, d.inN (g * W * g⁻¹) ↔ d.inN W)
    (hlog : ∀ g ∈ G.carrier, ∀ W, d.inN W → d.log (g * W * g⁻¹) = Ad g (d.log W))
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.carrier) (μ : LBond S → Mat) :
    blockOperator hG S (d.gauge u) (fun c ↦ Ad (SFCov.uC S u c) (μ c)) =
      fun c ↦ Ad (SFCov.uC S u c) (blockOperator hG S d μ c) :=
  (hd.averagesCovariant_of_mem hN hlog hu).blockOperator_gauge hG
    (fun x ↦ GaugeGroup.carrier_le_lieCStabilizer (hu x)) μ

end PairConcrete

end CoreLean
