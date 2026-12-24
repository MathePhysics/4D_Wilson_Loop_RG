module

public import CoreLean.UnitLatticeIVGauge

@[expose] public section

/-! # The proof of `thm:unit-lattice`(iv)(a): the covariance of the second order of the averages

The operator `Δ^{(2)}` of `def:landau-operators` is built from `𝖢^{(2)}(A₁, A₂)(c) = (2a_c)⁻¹D²B^{(j)}(c)(0)(A₁, A₂)`
(`C2`), the part of the second order of the averages. Its covariance under a gauge transformation `u` follows from that
of the averages near `0`:
* `relLog_gauge_eventually`: at one level, `(1/i)log𝓜_{V^u}(Ad_uB)(c) = Ad_{u(c₋)}(1/i)log𝓜_V(B)(c)` for `B` near `0`
  (`relAvg_gauge`, `eventually_goodAt`);
* `Bseq_gauge_eventually`: on a cone family of bonds (`ConeClosed`), `B^{(j)}(U^u; Ad_uB₀) = Ad_{u(L^jy)}B^{(j)}(U; B₀)`
  for `B₀` near `0`, by induction on the level, the averages reading only the bonds of the box (`relLog_restrict`);
* `fderiv2_of_eventuallyEq`: two functions which agree near `0` up to linear maps have the corresponding second
  derivatives at `0`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RelativeAverage

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The covariance of `(1/i)log𝓜` near `0`**: if the transports from both ends of the bond are good at `V`, then
for `B` near `0`, `(1/i)log𝓜_{V^u}(Ad_uB)(c) = Ad_{u(c₋)}(1/i)log𝓜_V(B)(c)` (`relAvg_gauge`). -/
theorem relLog_gauge_eventually {n : ℕ} [NeZero n] {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ}
    (u : Site n → GLN) (hg : GoodAt V y h) (hg' : GoodAt V (cPlus y μ h) h)
    (hu : ∀ X : Mat, ‖Ad (u y) X‖ ≤ 2 * ‖X‖) (hu' : ∀ X : Mat, ‖Ad (u (cPlus y μ h)) X‖ ≤ 2 * ‖X‖) :
    (fun B => relLog (V.gauge u) (AdF u B) y μ h) =ᶠ[𝓝 0] (fun B => Ad (u y) (relLog V B y μ h)) := by
  filter_upwards [eventually_goodAt hg, eventually_goodAt hg'] with B hB1 hB2
  exact relLog_of_relAvg (u y)
    (relAvg_gauge V u B y μ h hu hu' hg.expsG_le hB1.expsG_le hg'.expsG_le hB2.expsG_le)

end RelativeAverage

namespace LocalLevels

open Lattices SequenceIndex MultiscaleAverages SequenceAverages SequenceOperators PairConcrete RelativeAverage

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

attribute [local instance] Classical.propDecidable

variable (h m k : ℕ)

/-- The forms `B^{(j)}(U; B₀)` restricted to the box of a bond tend to `0` with `B₀` if their components on the box
are analytic at `0` (they vanish at `0`, `Bseq_zero`). -/
lemma restrictF_Bseq_tendsto (U : Config N (nn h m k 0)) (j : ℕ) (y' : Site (nn h m k j)) (κ : Fin 4)
    (han : ∀ ρ z, InBoxB y' h κ z → InBoxB y' h κ (z + unit _ ρ) →
      AnalyticAt ℂ (fun B0 => Bseq h m k (fun _ => True) logM U B0 j ρ z) 0) :
    Tendsto (fun B0 => restrictF (Bseq h m k (fun _ => True) logM U B0 j) (InBoxB y' h κ)) (𝓝 0) (𝓝 0) := by
  have hin : AnalyticAt ℂ (fun B0 => restrictF (Bseq h m k (fun _ => True) logM U B0 j) (InBoxB y' h κ)) 0 := by
    refine analyticAt_pi_iff.2 fun ρ => analyticAt_pi_iff.2 fun z => ?_
    by_cases hz : InBoxB y' h κ z ∧ InBoxB y' h κ (z + unit _ ρ)
    · simp only [restrictF, if_pos hz]
      exact han ρ z hz.1 hz.2
    · simp only [restrictF, if_neg hz]
      exact analyticAt_const
  have h0 : restrictF (Bseq h m k (fun _ => True) logM U 0 j) (InBoxB y' h κ) = 0 := by
    rw [RemainderLink.Bseq_zero]; funext ρ z; simp [restrictF]
  have := hin.continuousAt.tendsto
  rwa [h0] at this

/-- **One level of the covariance of `B^{(j)}` near `0`**: if the covariance holds near `0` at the bonds of the box of
`(κ, y)` at the level `j`, and the transports from both ends of the box are good at `M^j(U)`, then it holds at
`(κ, y)` at the level `j + 1`. -/
lemma Bseq_gauge_step (U : Config N (nn h m k 0)) (u : Site (nn h m k 0) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖) (j : ℕ) (hjk : j < k) (κ : Fin 4) (y : Site (nn h m k (j + 1)))
    (hg1 : GoodAt (Mpow h m k (fun _ => True) logM U j) (up h m k j y) h)
    (hg2 : GoodAt (Mpow h m k (fun _ => True) logM U j) (cPlus (up h m k j y) κ h) h)
    (han : ∀ ρ z, InBoxB (up h m k j y) h κ z → InBoxB (up h m k j y) h κ (z + unit _ ρ) →
      AnalyticAt ℂ (fun B0 => Bseq h m k (fun _ => True) logM U B0 j ρ z) 0)
    (IH : ∀ ρ z, InBoxB (up h m k j y) h κ z → InBoxB (up h m k j y) h κ (z + unit _ ρ) →
      ∀ᶠ B0 in 𝓝 (0 : Form1 N (nn h m k 0)),
        Bseq h m k (fun _ => True) logM (U.gauge u) (AdF1 u B0) j ρ z =
          Ad (u (SFCov.ups h m k j z)) (Bseq h m k (fun _ => True) logM U B0 j ρ z)) :
    ∀ᶠ B0 in 𝓝 (0 : Form1 N (nn h m k 0)),
      Bseq h m k (fun _ => True) logM (U.gauge u) (AdF1 u B0) (j + 1) κ y =
        Ad (u (SFCov.ups h m k (j + 1) y)) (Bseq h m k (fun _ => True) logM U B0 (j + 1) κ y) := by
  have hn := CoreLean.MultiscaleAverages.four_mul_add_two_le_nn h m k j hjk
  have hrel := (relLog_gauge_eventually (u ∘ SFCov.ups h m k j) hg1 hg2 (hu _) (hu _)).comp_tendsto
    (restrictF_Bseq_tendsto h m k U j (up h m k j y) κ han)
  have hIH : ∀ᶠ B0 in 𝓝 (0 : Form1 N (nn h m k 0)), ∀ ρ z,
      InBoxB (up h m k j y) h κ z ∧ InBoxB (up h m k j y) h κ (z + unit _ ρ) →
      Bseq h m k (fun _ => True) logM (U.gauge u) (AdF1 u B0) j ρ z =
        Ad (u (SFCov.ups h m k j z)) (Bseq h m k (fun _ => True) logM U B0 j ρ z) := by
    refine Filter.eventually_all.2 fun ρ => Filter.eventually_all.2 fun z => ?_
    by_cases hb : InBoxB (up h m k j y) h κ z ∧ InBoxB (up h m k j y) h κ (z + unit _ ρ)
    · filter_upwards [IH ρ z hb.1 hb.2] with B0 hB0 _
      exact hB0
    · exact Filter.Eventually.of_forall fun B0 h' => absurd h' hb
  filter_upwards [hIH, hrel] with B0 hB0 hr
  have e1 : restrictF (Bseq h m k (fun _ => True) logM (U.gauge u) (AdF1 u B0) j) (InBoxB (up h m k j y) h κ) =
      AdF (u ∘ SFCov.ups h m k j) (restrictF (Bseq h m k (fun _ => True) logM U B0 j) (InBoxB (up h m k j y) h κ)) := by
    funext ρ z
    simp only [restrictF, AdF]
    split_ifs with hz
    · exact hB0 ρ z hz
    · simp [Ad]
  have eL : Bseq h m k (fun _ => True) logM (U.gauge u) (AdF1 u B0) (j + 1) κ y =
      relLog (Mpow h m k (fun _ => True) logM (U.gauge u) j)
        (restrictF (Bseq h m k (fun _ => True) logM (U.gauge u) (AdF1 u B0) j) (InBoxB (up h m k j y) h κ))
          (up h m k j y) κ h := relLog_restrict hn _ _ _ _
  have eR : Bseq h m k (fun _ => True) logM U B0 (j + 1) κ y =
      relLog (Mpow h m k (fun _ => True) logM U j)
        (restrictF (Bseq h m k (fun _ => True) logM U B0 j) (InBoxB (up h m k j y) h κ)) (up h m k j y) κ h :=
    relLog_restrict hn _ _ _ _
  rw [eL, eR, SFCov.Mpow_gauge h m k U u j hjk.le, e1]
  exact hr

/-- **The covariance of `B^{(j)}` near `0` on a cone family**: if the transports from both ends of the box of every
bond of the family are good at the averaged configuration and `AnAt` holds there, then for `B₀` near `0`,
`B^{(j)}(U^u; Ad_uB₀)(κ, y) = Ad_{u(L^jy)}B^{(j)}(U; B₀)(κ, y)` (induction on `j` with `Bseq_gauge_step`, the
components on the boxes being analytic by `Bseq_comp_analyticAt`). -/
theorem Bseq_gauge_eventually (U : Config N (nn h m k 0)) (u : Site (nn h m k 0) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (Fam : ∀ l, Set (Fin 4 × Site (nn h m k l))) (K : ℕ) (hK : K ≤ k) (hcl : ConeClosed h m k Fam K)
    (hgood : ∀ l < K, ∀ κ y, (κ, y) ∈ Fam (l + 1) →
      GoodAt (Mpow h m k (fun _ => True) logM U l) (up h m k l y) h ∧
      GoodAt (Mpow h m k (fun _ => True) logM U l) (cPlus (up h m k l y) κ h) h)
    (han : ∀ l < K, ∀ κ y, (κ, y) ∈ Fam (l + 1) → AnAt (Mpow h m k (fun _ => True) logM U l) (up h m k l y) κ h) :
    ∀ j ≤ K, ∀ κ y, (κ, y) ∈ Fam j →
      ∀ᶠ B0 in 𝓝 (0 : Form1 N (nn h m k 0)),
        Bseq h m k (fun _ => True) logM (U.gauge u) (AdF1 u B0) j κ y =
          Ad (u (SFCov.ups h m k j y)) (Bseq h m k (fun _ => True) logM U B0 j κ y) := by
  classical
  intro j
  induction j with
  | zero => intro _ κ y _; exact Filter.Eventually.of_forall fun B0 => rfl
  | succ j ih =>
      intro hj κ y hy
      have hB := Bseq_comp_analyticAt h m k (fun _ => True) logM U Fam K hK hcl han
      exact Bseq_gauge_step h m k U u hu j (by omega) κ y (hgood j (by omega) κ y hy).1
        (hgood j (by omega) κ y hy).2
        (fun ρ z h1 h2 => hB j (by omega) ρ z (hcl j (by omega) κ y hy ρ z h1 h2))
        (fun ρ z h1 h2 => ih (by omega) ρ z (hcl j (by omega) κ y hy ρ z h1 h2))

end LocalLevels

/-! ### Second derivatives of functions which agree near `0` up to linear isomorphisms -/

/-- **Second derivatives along linear isomorphisms**: if `f ∘ T = M ∘ g` near `0`, then
`D²f(0)(Ta, Tb) = M D²g(0)(a, b)` (`iteratedFDeriv` of compositions with continuous linear equivalences). -/
lemma fderiv2_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {f g : E → F} (T : E ≃L[ℂ] E) (M : F ≃L[ℂ] F)
    (h : (fun x => f (T x)) =ᶠ[𝓝 0] (fun x => M (g x))) (a b : E) :
    fderiv ℂ (fderiv ℂ f) 0 (T a) (T b) = M (fderiv ℂ (fderiv ℂ g) 0 a b) := by
  have h2 := (h.iteratedFDeriv (𝕜 := ℂ) 2).eq_of_nhds
  have hl : iteratedFDeriv ℂ 2 (fun x => f (T x)) 0 =
      (iteratedFDeriv ℂ 2 f (T 0)).compContinuousLinearMap fun _ => (T : E →L[ℂ] E) := by
    have := T.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (T 0)) 2
    simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at this
    exact this
  have hr : iteratedFDeriv ℂ 2 (fun x => M (g x)) 0 =
      (M : F →L[ℂ] F).compContinuousMultilinearMap (iteratedFDeriv ℂ 2 g 0) :=
    M.iteratedFDeriv_comp_left
  rw [hl, hr, map_zero] at h2
  have e := congrArg (fun Φ => Φ ![a, b]) h2
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at e
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at e
  simpa using e

namespace RelativeAverage

variable {N : ℕ} {n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `Ad_u` on `1`-forms as a continuous linear isomorphism. -/
def adFEquiv (u : Site n → GLN) : (Fin 4 → Site n → Mat) ≃L[ℂ] (Fin 4 → Site n → Mat) :=
  ContinuousLinearEquiv.equivOfInverse (AdFL u) (AdFL fun z => (u z)⁻¹)
    (fun B => by funext μ z; simp only [AdFL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      AdF, ← Ad_mul, inv_mul_cancel, Ad_one])
    (fun B => by funext μ z; simp only [AdFL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      AdF, ← Ad_mul, mul_inv_cancel, Ad_one])

/-- `Ad_W` on matrices as a continuous linear isomorphism. -/
def adEquiv (W : GLN) : Mat ≃L[ℂ] Mat :=
  ContinuousLinearEquiv.equivOfInverse (AdL W) (AdL W⁻¹)
    (fun X => by simp only [AdL_apply, ← Ad_mul, inv_mul_cancel, Ad_one])
    (fun X => by simp only [AdL_apply, ← Ad_mul, mul_inv_cancel, Ad_one])

lemma adFEquiv_apply (u : Site n → GLN) (B : Fin 4 → Site n → Mat) : adFEquiv u B = AdF u B := rfl

lemma adEquiv_apply (W : GLN) (X : Mat) : adEquiv W X = Ad W X := rfl

end RelativeAverage

namespace WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SequenceIndex PairConcrete RelativeAverage
  MultiscaleAverages

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **The conditions of the covariance of the second order of the averages**: a cone family of bonds of the levels
which contains the bonds of the layers, at whose boxes the transports of the averaged configurations are good at both
ends and `(1/i)log𝓜` is analytic at `0`. -/
structure SecondCovHyp (V : Config N (SequenceAverages.N0 S)) where
  Fam : ∀ l, Set (Fin 4 × Site (nn (hS S) S.mT S.k l))
  closed : LocalLevels.ConeClosed (hS S) S.mT S.k Fam S.k
  layers : LocalLevels.HasLayers S Fam
  good : ∀ l < S.k, ∀ κ y, (κ, y) ∈ Fam (l + 1) →
    GoodAt (Mpow (hS S) S.mT S.k (fun _ => True) logM V l) (up (hS S) S.mT S.k l y) (hS S) ∧
    GoodAt (Mpow (hS S) S.mT S.k (fun _ => True) logM V l) (cPlus (up (hS S) S.mT S.k l y) κ (hS S)) (hS S)
  an : ∀ l < S.k, ∀ κ y, (κ, y) ∈ Fam (l + 1) →
    LocalLevels.AnAt (Mpow (hS S) S.mT S.k (fun _ => True) logM V l) (up (hS S) S.mT S.k l y) κ (hS S)

/-- **The second order of the averages is covariant**: `𝖢^{(2)}(V^u)(Ad_uA₁, Ad_uA₂)(c) = Ad_{u(c₋)}𝖢^{(2)}(V)(A₁, A₂)(c)`
(`Bseq_gauge_eventually` at the bond `c`, along `A ↦ a₀A`, and `fderiv2_of_eventuallyEq`). -/
theorem C2_gauge (V : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖) (hV : SecondCovHyp V)
    (A₁ A₂ : Form1 N (SequenceAverages.N0 S)) (c : LBond S) :
    C2 S (fun _ => True) logM (V.gauge u) (AdF1 u A₁) (AdF1 u A₂) c =
      Ad (SFCov.uC S u c) (C2 S (fun _ => True) logM V A₁ A₂ c) := by
  have hB := LocalLevels.Bseq_gauge_eventually (hS S) S.mT S.k V u hu hV.Fam S.k le_rfl hV.closed hV.good hV.an
    c.1.1 c.2.1 c.1.2.2 (crd S c.1.1 c.1.2.1) (hV.layers c)
  have hs : Tendsto (fun A : Form1 N (SequenceAverages.N0 S) => aC S • A) (𝓝 0) (𝓝 0) := by
    have := (continuous_const_smul (aC S)).tendsto (0 : Form1 N (SequenceAverages.N0 S))
    rwa [smul_zero] at this
  have hev : (fun A => remMap S (fun _ => True) logM (V.gauge u) c (adFEquiv u A)) =ᶠ[𝓝 0]
      (fun A => adEquiv (SFCov.uC S u c) (remMap S (fun _ => True) logM V c A)) := by
    filter_upwards [hs.eventually hB] with A hA
    have e : aC S • AdF u A = AdF1 u (aC S • A) := by
      funext μ z; simp only [AdF, AdF1, Pi.smul_apply, Ad_smul]
    show Bseq (hS S) S.mT S.k (fun _ => True) logM (V.gauge u) (aC S • AdF u A) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) =
      Ad (SFCov.uC S u c) (Bseq (hS S) S.mT S.k (fun _ => True) logM V (aC S • A) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    rw [e]
    exact hA
  have h2 := fderiv2_of_eventuallyEq (adFEquiv u) (adEquiv (SFCov.uC S u c)) hev A₁ A₂
  simp only [C2, LinearMap.mk₂_apply]
  rw [show AdF1 u A₁ = adFEquiv u A₁ from rfl, show AdF1 u A₂ = adFEquiv u A₂ from rfl, h2, adEquiv_apply, Ad_smul]

set_option quotPrecheck false in
set_option hygiene false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **`Δ^{(2)}` is covariant** (`symOp` of `2⟨𝖢^{(2)}(A, B), H_π^TJ⟩`; `C2_gauge`, the transposed current and the layer
pairing covariant). -/
lemma dirichletDelta2_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (hV : SecondCovHyp V) (ΩD : Set (Tor (ellT S.L S.mT))) (J A : Form1 N (SequenceAverages.N0 S)) :
    dirichletDelta2 hG ΩD (V.gauge u) (AdF1 u J) (AdF1 u A) = AdF1 u (dirichletDelta2 hG ΩD V J A) := by
  simp only [dirichletDelta2]
  refine symOp_conj _ _ _ _ (SFCov.AdL1 S u) (SFCov.AdL1 S (fun x => (u x)⁻¹)) (fun x => ?_)
    (fun x y => SFBounds.pairForm1_AdF1 _ u x y) (fun x y => ?_) A
  · change AdF1 u (AdF1 (fun x => (u x)⁻¹) x) = x
    funext μ z
    simp only [AdF1]
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  · change ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG ΩD (V.gauge u) (AdF1 u J)))
        (C2 S (fun _ => True) logM (V.gauge u) (AdF1 u x) (AdF1 u y)) =
      ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG ΩD V J)) (C2 S (fun _ => True) logM V x y)
    rw [dirichletHpiTransposeCurrent_gauge hG hu huG' hn hg ΩD J]
    have hC : C2 S (fun _ => True) logM (V.gauge u) (AdF1 u x) (AdF1 u y) =
        fun c => Ad (SFCov.uC S u c) (C2 S (fun _ => True) logM V x y c) :=
      funext fun c => C2_gauge V u hu.norm hV x y c
    rw [hC, LinearMap.smul_apply, LinearMap.smul_apply, pairLB_Ad]

/-- **`𝒫ᵀΔ^{(2)}𝒫` is covariant**. -/
lemma dirichletDelta2pi_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (hV : SecondCovHyp V) (ΩD : Set (Tor (ellT S.L S.mT))) (J A : Form1 N (SequenceAverages.N0 S)) :
    dirichletDelta2pi hG ΩD (V.gauge u) (AdF1 u J) (AdF1 u A) = AdF1 u (dirichletDelta2pi hG ΩD V J A) := by
  simp only [dirichletDelta2pi, LinearMap.comp_apply]
  rw [dirichletPcal_gauge hG hu ΩD J (AdF1 u J) A, dirichletDelta2_gauge hG hu huG' hn hg hV ΩD J,
    dirichletPcalT_gauge hG hu ΩD J (AdF1 u J)]

/-- **The operator of `G₁` is covariant**: `Δ_A − Δ_π − 𝒫ᵀΔ^{(2)}𝒫`. -/
lemma dirichletG1Operator_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (hV : SecondCovHyp V) (ΩD : Set (Tor (ellT S.L S.mT))) (J : Form1 N (SequenceAverages.N0 S)) :
    dirichletG1Operator hG ΩD (V.gauge u) (AdF1 u J) * SFCov.AdL1 S u =
      SFCov.AdL1 S u * dirichletG1Operator hG ΩD V J := by
  refine LinearMap.ext fun A => ?_
  simp only [dirichletG1Operator, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply]
  have hD := congrArg (fun T => T A)
    (SFBounds.DeltaAD_gauge_loc S hG V u hu.mem hu.norm hn hg hu.good 1 (S.ef ⁻¹' ΩD) (aC_ne S))
  simp only [Module.End.mul_apply] at hD
  replace hD : SFBounds.DeltaAD S hG (fun _ => True) logM (V.gauge u) 1 (S.ef ⁻¹' ΩD) (aC_ne S) (AdF1 u A) =
      AdF1 u (SFBounds.DeltaAD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) A) := hD
  change SFBounds.DeltaAD S hG (fun _ => True) logM (V.gauge u) 1 (S.ef ⁻¹' ΩD) (aC_ne S) (AdF1 u A) -
      (dirichletDeltaPi S hG data[V.gauge u, AdF1 u J, ΩD] (AdF1 u A) +
        dirichletDelta2pi hG ΩD (V.gauge u) (AdF1 u J) (AdF1 u A)) = _
  rw [hD, dirichletDeltaPi_gauge hG hu ΩD J A, dirichletDelta2pi_gauge hG hu huG' hn hg hV ΩD J A]
  change AdF1 u _ - (AdF1 u _ + AdF1 u _) = AdF1 u (_ - (_ + _))
  funext μ z
  simp only [AdF1, Pi.sub_apply, Pi.add_apply, Ad_sub, Ad_add]

/-- **`G₁` is covariant** (`cinv_conj`, `piF1_AdL1`). -/
lemma dirichletG1_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (hV : SecondCovHyp V) (ΩD : Set (Tor (ellT S.L S.mT))) (J A : Form1 N (SequenceAverages.N0 S)) :
    dirichletG1 hG ΩD (V.gauge u) (AdF1 u J) (AdF1 u A) = AdF1 u (dirichletG1 hG ΩD V J A) :=
  SFCov.cinv_conj (piF1 hG (S.ef ⁻¹' ΩD)) _ _ (SFCov.AdL1 S u) (SFCov.AdL1 S (fun x => (u x)⁻¹))
    (SFCov.AdL1_mul_inv S u) (SFCov.AdL1_inv_mul S u) (SFBounds.piF1_AdL1 S hG (S.ef ⁻¹' ΩD) u hu.mem)
    (dirichletG1Operator_gauge hG hu huG' hn hg hV ΩD J) A

/-- **`H₁` is covariant**: `H₁(V^u, Ad_uJ)(Ad_{u(c₋)}ν) = Ad_uH₁(V, J)ν`. -/
lemma dirichletH1_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (hV : SecondCovHyp V) (ΩD : Set (Tor (ellT S.L S.mT))) (J : Form1 N (SequenceAverages.N0 S))
    (ν : LBond S → Mat) :
    dirichletH1 hG ΩD (V.gauge u) (AdF1 u J) (fun c => Ad (SFCov.uC S u c) (ν c)) =
      AdF1 u (dirichletH1 hG ΩD V J ν) := by
  show dirichletG1 hG ΩD (V.gauge u) (AdF1 u J) (QseqStar S (fun _ => True) (fun W => LogM (W : Mat))
      (V.gauge u) (retainedLayerInverseL hG ΩD (V.gauge u) (dirichletG1 hG ΩD (V.gauge u) (AdF1 u J))
        (fun c => Ad (SFCov.uC S u c) (ν c)))) =
    AdF1 u (dirichletG1 hG ΩD V J (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) V
      (retainedLayerInverseL hG ΩD V (dirichletG1 hG ΩD V J) ν)))
  exact layerResponse_gauge hG hu huG' hn hg (dirichletG1 hG ΩD V J) (dirichletG1 hG ΩD (V.gauge u) (AdF1 u J))
    (fun A => dirichletG1_gauge hG hu huG' hn hg hV ΩD J A) ν

/-- **The layer inverse of `G₁` is covariant** (the first term of the form). -/
lemma layerInverseG1_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (hV : SecondCovHyp V) (ΩD : Set (Tor (ellT S.L S.mT))) (J : Form1 N (SequenceAverages.N0 S))
    (ν : LBond S → Mat) :
    retainedLayerInverseL hG ΩD (V.gauge u) (dirichletG1 hG ΩD (V.gauge u) (AdF1 u J))
        (fun c => Ad (SFCov.uC S u c) (ν c)) =
      fun c => Ad (SFCov.uC S u c) (retainedLayerInverseL hG ΩD V (dirichletG1 hG ΩD V J) ν c) :=
  layerInverse_gauge hG hu huG' hn hg _ _ (fun A => dirichletG1_gauge hG hu huG' hn hg hV ΩD J A) ν

end WalkLocal
end CoreLean

end
