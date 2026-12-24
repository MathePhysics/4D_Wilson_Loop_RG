module

public import CoreLean.RemJacW
public import CoreLean.RemBprimeLocal
public import CoreLean.UnitFormHolo
public import CoreLean.RetainedUnitLatticeKernel
public import CoreLean.RemLocalFamilies

@[expose] public section

/-! # The Jacobian terms at the configuration of a quadruple

`lem:remainder-local`(ii): `J_c = log det(I − (Lq_c)⁻¹K_c(B))` is holomorphic in the quadruple and in `A`. `K_c(B)` is the
derivative of `D̃(B)(c)` at the central bond, and `D̃(·)(c)` reads its argument on `B¹(c)` (`Dt_restrict'`); so `K_c(B)`
and `J_c(B)` depend on `B` through its restriction to `B¹(c)` (`KcW_restrict`), whose finitely many components are
holomorphic where those of `B` are. At `Mⁿ(P(p))` with `P` small on a set containing the box of `c`,
`(p, X) ↦ D̃_{Mⁿ(P(p))}(X)(c)` is jointly holomorphic (`moved_bond_analytic_small` on the parameters `(p, X)`), and
`JcW_analyticAt` gives the holomorphy of `J_c` (`JcW_moved_analyticAt`).
* `KcW_restrict`, `JcW_moved_analyticAt`. -/

open Matrix Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialReference AverageHolo

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`K_c(B)` depends on `B` through its restriction to `B¹(c)`.** -/
lemma KcW_restrict {h m k j : ℕ} [NeZero (nn h m k j)] (hn : 4 * h + 2 ≤ nn h m k j)
    (cset : Finset (Fin 4 × CoarseL h m k j)) (rM : ℝ) (W : Config N (nn h m k j)) (B : Form1 N (nn h m k j))
    {c : Fin 4 × CoarseL h m k j} (hc : c ∈ cset) :
    KcW cset rM W B c = KcW cset rM W (restrictC (cm h m k j c) h c.1 B) c := by
  classical
  have e : (fun Y : Mat => DsetW cset W (a7 h rM) (B + deltaB (cb h m k j c) Y) c) =
      fun Y : Mat => DsetW cset W (a7 h rM) (restrictC (cm h m k j c) h c.1 B + deltaB (cb h m k j c) Y) c := by
    funext Y
    simp only [DsetW, if_pos hc]
    refine Dt_restrict' hn W _ _ _ ?_
    rw [restrictC_add, restrictC_add, restrictC_restrictC]
  unfold KcW
  rw [e]

/-- **`J_c` at `Mⁿ` of a moving configuration is holomorphic**: under the smallness at the scale `n` on a set `Q`
containing the box of `c`, for a family `B(p)` whose components on the bonds of `B¹(c)` are holomorphic, with
`‖B(p₀)‖_c < a₇` and the determinant at `p₀` off the negative axis. -/
theorem JcW_moved_analyticAt (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (hh : 1 ≤ h) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ < c₀ →
      SmallWith G S n Q U0 B α α₁ →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : E → Config N (SequenceAverages.N0 S)) (p₀ : E),
      (∀ μ z, AnalyticAt ℂ (fun p => ((P p μ z : GLN) : Mat)) p₀) →
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → P p₀ μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) {c : Fin 4 × CoarseL (hS S) S.mT S.k n}, c ∈ cset →
      (⋃ z ∈ DeltaP (cm (hS S) S.mT S.k n c) (hS S), blockN S n z) ⊆ Q →
      ∀ (Bf : E → Form1 N (nn (hS S) S.mT S.k n)),
      (∀ ν z, BondBc (cm (hS S) S.mT S.k n c) (hS S) c.1 ν z → AnalyticAt ℂ (fun p => Bf p ν z) p₀) →
      normC (cm (hS S) S.mT S.k n c) (hS S) c.1 (Bf p₀) < a7 (hS S) rM →
      detLie hG (ContinuousLinearMap.id ℂ Mat - (qinvW (Vq (hS S) S.mT S.k (P p₀) n) c).comp
        (KcW cset rM (Vq (hS S) S.mT S.k (P p₀) n) (Bf p₀) c)) ∈ Complex.slitPlane →
      AnalyticAt ℂ (fun p => JcW hG cset rM (Vq (hS S) S.mT S.k (P p) n) (Bf p) c) p₀ := by
  obtain ⟨c₀, hc₀, hMB⟩ := moved_bond_analytic_small G hGc hN h hh rM hrM
  refine ⟨c₀, hc₀, fun S hSh hlev n hn Q U0 B α α₁ hα hα₁ hαc hSW E _ _ P p₀ hP hPQ cset c hc hbox Bf hBf hBa
    hslit => ?_⟩
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := le_trans (by omega) (hlev n)
  set r : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (nn (hS S) S.mT S.k n) :=
    fun X => restrictC (cm (hS S) S.mT S.k n c) (hS S) c.1 X with hr
  -- the restricted family is holomorphic
  have hBr : AnalyticAt ℂ (fun p => r (Bf p)) p₀ := by
    refine analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun z => ?_
    by_cases hb : BondBc (cm (hS S) S.mT S.k n c) (hS S) c.1 ν z
    · simp only [restrictC_of_bond hb]; exact hBf ν z hb
    · simp only [restrictC_of_not_bond hb]; exact analyticAt_const
  -- `D̃` at `Mⁿ(P(p))` jointly in `(p, X)`
  have hP' : ∀ μ z, AnalyticAt ℂ (fun q : E × Form1 N (nn (hS S) S.mT S.k n) =>
      ((P q.1 μ z : GLN) : Mat)) (p₀, r (Bf p₀)) := fun μ z =>
    AnalyticAt.comp_of_eq (g := fun p => ((P p μ z : GLN) : Mat)) (hP μ z) analyticAt_fst rfl
  have H := hMB S hSh hlev hn hα hα₁ hαc hSW (fun q : E × Form1 N (nn (hS S) S.mT S.k n) => P q.1)
    (p₀, r (Bf p₀)) hP' hPQ (cm (hS S) S.mT S.k n c) c.1 hbox
  have hDj := H.2.2.2.2 Prod.snd analyticAt_snd (by
    show normC _ _ _ (r (Bf p₀)) < _
    rw [hr, normC, restrictC_restrictC]; exact hBa)
  have Hp := hMB S hSh hlev hn hα hα₁ hαc hSW P p₀ hP hPQ (cm (hS S) S.mT S.k n c) c.1 hbox
  have h1 := JcW_analyticAt hG cset rM (fun p => Vq (hS S) S.mT S.k (P p) n) (fun p => r (Bf p)) p₀ hBr hc Hp.2.1
    hDj (by rw [← KcW_restrict hroom cset rM _ (Bf p₀) hc]; exact hslit)
  refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
  show JcW hG cset rM _ (r (Bf p)) c = JcW hG cset rM _ (Bf p) c
  simp only [JcW, hr, ← KcW_restrict hroom cset rM _ (Bf p) hc]


section Families

open SequenceIndex RetainedGauge RetainedVariational WalkLocal BlockFormDirichlet PairConcrete BlockPaths

variable {G : GaugeGroup N}

/-- **The terms of the Jacobian at a configuration** `W`: `J_c` for `c ∈ c'` and `J_b` for `b ∈ b'`. -/
def jacRW (hG : G.LieInput) {h m k j : ℕ} (cset : Finset (Fin 4 × CoarseL h m k j))
    (bset : Finset (Fin 4 × FineL h m k j)) (rM : ℝ) (W : Config N (nn h m k j)) (g : ℝ) :
    (Fin 4 × CoarseL h m k j) ⊕ (Fin 4 × FineL h m k j) → Form1 N (nn h m k j) → ℂ
  | Sum.inl c => fun A => JcW hG cset rM W (CmapW cset bset W ((g : ℂ) • A)) c
  | Sum.inr b => fun A => Complex.log (detC hG (BprimeW cset bset rM W ((g : ℂ) • A) b.1 b.2))

/-- **The terms of the Jacobian of a setting are those at its reference configuration.** -/
theorem jacR_eq_W (hG : G.LieInput) {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j) (g : ℝ) :
    jacR hG σ g = jacRW hG σ.cset σ.bset rM σ.Vref g := by
  funext r A
  cases r <;> rfl

open Classical in
/-- **The gauge-fixing terms at a configuration** `W`: `G_y(A) = 𝐆`-term of `e^{iB'}W` at `y ∈ Γ_{n+1}`. -/
def gaugeYW (S : SeqDom) (n : ℕ) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM : ℝ) (W : Config N (nn (hS S) S.mT S.k n)) (g : ℝ)
    (y : Site (nn (hS S) S.mT S.k (n + 1))) (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  if levelPoint S (n + 1) y ∈ S.Γ (n + 1) then
    gaugeTerm W (BprimeW cset bset rM W ((g : ℂ) • A)) (up (hS S) S.mT S.k n y) (hS S)
  else 0

/-- **The gauge-fixing terms of a setting are those at its reference configuration.** -/
theorem gaugeY_eq_W (S : SeqDom) (n : ℕ) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (g : ℝ) :
    gaugeY S n σ g = gaugeYW S n σ.cset σ.bset rM σ.Vref g := by
  funext y A
  rfl

end Families

end RetainedUnit
end CoreLean
