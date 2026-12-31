module

public import CoreLean.WilsonLoop.Core.EvaluationPairs
public import CoreLean.WilsonLoop.Core.Formations
public import CoreLean.WilsonLoop.Core.FinerMove
public import CoreLean.WilsonLoop.Core.JoinedPairs
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes
public import CoreLean.NearActionBound
public import CoreLean.SA2i
public import CoreLean.DD1a
public import CoreLean.DA2
public import CoreLean.SupportContinuation

@[expose] public section

/-!
# The pairs of the coordinates at the trivial pair

`lem:trivial-coordinates`(i) (Core, `BALABAN_CORE.tex`): the pair of a quintuple `P` with `𝒩_Z(P) < 1` is a pair of `𝔈_j(X; θρ)`.

* `IsFreeField.explicit_trivial`: `cor:membership-free` over the trivial pair, at the scale of the free field, the second entry having
  the size `ρ_{0,i}/(2C_J)`: the pair `(e^{ia₀𝐁}, 𝐉)` satisfies the explicit conditions with the radii `ρ⁺`.
* `StepRadii.trivWeights`: the weights of the seminorm `𝒩_Z` for the radii of the pairs.
* `quint_free`, `joined_free`: the pair with the free field of the quintuple, and that it is joined to real pairs.
* `joined_quint`: **the statement**: the pair of the quintuple is joined to real pairs within `𝔈_j(X; θρ)`, if the trivial pair is a root.
-/

open Set
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-! ### Numbers at the trivial gauge field -/

omit [NeZero N] in
/-- The transports of the trivial configuration. -/
theorem hol_trivial (γ : List (Bond (SequenceAverages.N0 S))) : (1 : Cfg).hol γ = 1 := by
  unfold Config.hol
  refine List.prod_eq_one fun g hg => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hg
  unfold Config.val
  split_ifs <;> simp

omit [NeZero N] in
theorem a0_le_sp (i : ℕ) : a0 S ≤ sp S.L S.k i := by
  have e : sp S.L S.k 0 = a0 S := by simp [sp, a0]
  rw [← e]; unfold sp
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) (Nat.zero_le i)) (eta_pos S.Lpos).le

/-- The Hölder number of a function at the trivial gauge field, from its bound without transports. -/
theorem holder_trivial {X : Set Torus} {j : ℕ} {β c : ℝ} {O : Finset (Fin 4 → ℤ)} {hO : O.Nonempty} {f : Fine → Mat}
    (h : HolderF S X j β O hO f c) {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))} (hbox : pairBox S O hO x x' ⊆ X)
    (hne : x ≠ x') (hd : Blocks.d1 x x' ≤ S.L ^ j) :
    ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad ((1 : Cfg).hol γ) (f x') - f x‖ ≤ c := by
  have hd0 : (0 : ℝ) < (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  have h1 : 0 < ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β := Real.rpow_pos_of_pos (div_pos hd0 hLj) _
  rw [hol_trivial, Ad_one, Real.rpow_neg (div_pos hd0 hLj).le, inv_mul_le_iff₀ h1, mul_comm]
  exact h x x' hbox hne hd

/-- The two numbers of a `0`-form at the trivial gauge field. -/
theorem Flat0.numbers {X : Set Torus} {j : ℕ} {β h : ℝ} (hh : 0 ≤ h) {ψ : Form0 N (SequenceAverages.N0 S)} (H : Flat0 S X j β h ψ) :
    sp S.L S.k j ^ 2 * sup0On S X ψ ≤ h ∧ sp S.L S.k j ^ 2 * holder0On S X j 1 β ψ ≤ h := by
  have hs2 : 0 < sp S.L S.k j ^ 2 := pow_pos (Lattices.sp_pos S.Lpos j) 2
  refine ⟨?_, ?_⟩
  · rw [← le_div_iff₀' hs2]
    exact (supOn_le_iff (div_nonneg hh hs2.le)).2 fun x hx => (le_div_iff₀' hs2).2 (H.sup x hx)
  · rw [← le_div_iff₀' hs2]
    exact (holderNormOn_le_iff (div_nonneg hh hs2.le)).2 fun _ x x' γ hbox hne hd _ => holder_trivial H.holder hbox hne hd

/-- **A plaquette of `e^{ia₀𝐁}`**, from `a_i‖𝐁‖` and `a_i²‖∇𝐁‖`. -/
theorem hs_plaq_exp_le {X : Set Torus} {i : ℕ} {h : ℝ} (hh : 0 ≤ h) (h16 : 16 * h ≤ 1) {B : Forms} (hB : Lip1 S X i h B) {μ ν : Fin 4}
    {x : Fine} (hP : PlaqIn (fineSet S X) μ ν x) :
    hs ((plaq (expMul (aC S) B 1) μ ν x : Mat) - 1) ≤ 3 * h * (a0 S / sp S.L S.k i) ^ 2 := by
  have hsi := Lattices.sp_pos (k := S.k) S.Lpos i
  have ha := a0_pos S
  have hna : ‖aC S‖ = a0 S := WalkFamilies.norm_aC S
  have e : expMul (aC S) B 1 = AverageHolo.moveC RelativeAverage.oneC (aC S • B) := by
    funext κ y
    show expU ((Complex.I * aC S) • B κ y) * 1 = expU (Complex.I • (aC S • B κ y)) * 1
    rw [mul_smul]
  have hsup : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → ‖B κ y‖ ≤ h / sp S.L S.k i := fun κ y hy => (le_div_iff₀' hsi).2 (hB.sup κ y hy)
  have hgr : ∀ κ ρ, PlaqIn (fineSet S X) κ ρ x → ‖B ρ (x + unit _ κ) - B ρ x‖ ≤ ‖aC S‖ * (h / sp S.L S.k i ^ 2) := fun κ ρ hκ => by
    have h1 := hB.grad κ ρ x hκ
    rw [dF, norm_smul, norm_inv, ← le_div_iff₀' (pow_pos hsi 2), inv_mul_le_iff₀ (by rw [hna]; exact ha)] at h1
    exact h1
  have hP' : PlaqIn (fineSet S X) ν μ x := ⟨hP.1, hP.2.2.1, hP.2.1, by rw [add_right_comm]; exact hP.2.2.2⟩
  have hq : a0 S / sp S.L S.k i ≤ 1 := (div_le_one hsi).2 (a0_le_sp i)
  have h0 : 0 ≤ a0 S / sp S.L S.k i := (div_pos ha hsi).le
  have h2 := plaq_move_le (aC S) B μ ν x (hsup μ x ⟨hP.1, hP.2.1⟩) (hsup ν _ ⟨hP.2.1, hP.2.2.2⟩)
    (hsup μ _ ⟨hP.2.2.1, by rw [add_right_comm]; exact hP.2.2.2⟩) (hsup ν x ⟨hP.1, hP.2.2.1⟩) (hgr μ ν hP) (hgr ν μ hP')
    (by
      rw [hna]
      have h3 := mul_le_mul_of_nonneg_right hq hh
      have e1 : a0 S * (4 * (h / sp S.L S.k i)) = 4 * (a0 S / sp S.L S.k i * h) := by ring
      rw [e1]; linarith only [h3, h16, hh])
  rw [e]
  refine (hs_le_opNorm (NeZero.pos N) _).trans (h2.trans ?_)
  have e2 : 2 * ‖aC S‖ ^ 2 * (h / sp S.L S.k i ^ 2) + (‖aC S‖ * (4 * (h / sp S.L S.k i))) ^ 2 =
      (2 * h + 16 * h * h) * (a0 S / sp S.L S.k i) ^ 2 := by rw [hna]; ring
  rw [e2]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h16 hh
  linarith only [h4]

/-! ### The explicit conditions -/

section Explicit

variable {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii}

omit [NeZero N] in
/-- The trivial gauge field satisfies (E2) with the gauges `1` and the forms `0`. -/
theorem layerGauges_trivial {Br : ℝ} (hBr : 0 ≤ Br) {Ω : ℕ → Set Torus} {j : ℕ} {X : Set Torus} {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) :
    LayerGauges S G Br Ω j X r 1 := by
  have key : ∀ (D : Set (Fin 4 → ℤ)) (s t : ℝ), 0 ≤ t → HasGaugeOn G (a0 S) (1 : Cfg) D s t := fun D s t ht =>
    ⟨fun _ => 1, fun _ _ => 0, fun μ z _ _ => ⟨G.zero_mem_lie, by
      have h0 : expU (0 : Mat) = 1 := Units.ext (by rw [expU_val, NormedSpace.exp_zero, Units.val_one])
      rw [smul_zero, h0]; simp, by rw [norm_zero, mul_zero]; exact ht⟩, fun _ _ _ _ _ _ _ => by simpa using ht⟩
  have hn : ∀ (B : CoverBox) (i : ℕ), 0 ≤ B.side * a0 S / sp S.L S.k i * Br * r i := fun B i =>
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (a0_pos S).le) (Lattices.sp_pos S.Lpos i).le) hBr) (hr i)
  exact ⟨fun i _ B _ => key _ _ _ (hn B i), fun B _ _ => key _ _ _ (hn B j)⟩

/-- **The explicit conditions of a pair with a free field over the trivial pair** (`cor:membership-free`), at the scale of the field and for
the sequence of the whole torus. -/
theorem IsFreeField.explicit_trivial (hρ : ρ.IsValid N S.L) {i : ℕ} {X : Set Torus} {B J : Forms} (h : IsFreeField Q ρ i X 1 B J)
    (hJ0 : 0 ≤ ρ.ρ₀ i / ρ.CJ / 2) {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Forms}
    (hK : DivergenceFormsOn S hG Q.βd X 1 i (ρ.ρ₀ i / ρ.CJ / 2) J K ψ p) :
    ExplicitConditions S G Q.βd (fun _ => Set.univ) i X (ρ.factor .large i) ρ.ρ₀ ρ.ρ₁ ρ.CJ (expMul (aC S) B 1) J 1 B K ψ p := by
  have hsi := Lattices.sp_pos (k := S.k) S.Lpos i
  have hρ0 := hρ.ρ₀_nonneg i
  have hρ1 := hρ.ρ₁_nonneg i
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  -- the numbers
  have hθβ : ρ.θ * ρ.β / 4 ≤ 1 / 16 := by
    have := mul_le_mul hρ.lt_one.le hρ.β_le hρ.β_nonneg zero_le_one
    linarith only [this]
  have hc2 : 13 * (ρ.Cα * ρ.c) ≤ 1 / 16 := by
    have h1 := mul_le_mul_of_nonneg_right hρ.one_le_CJ (mul_nonneg (zero_le_one.trans hρ.one_le_Cα) hρ.c_nonneg)
    have h2 : 13 * (ρ.CJ * (ρ.Cα * ρ.c)) ≤ (13 + 3 * (1024 * N)) * (ρ.CJ * (ρ.Cα * ρ.c)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hN1])
        (mul_nonneg (zero_le_one.trans hρ.one_le_CJ) (mul_nonneg (zero_le_one.trans hρ.one_le_Cα) hρ.c_nonneg))
    linarith only [h1, h2, hρ.step, hθβ]
  have hc1 : 13 * ρ.c ≤ 1 / 16 := by
    have h1 := mul_le_mul_of_nonneg_right hρ.one_le_Cα hρ.c_nonneg
    linarith only [h1, hc2]
  have hρle : ρ.ρ₀ i ≤ 1 := by
    have hsq : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 hN1
    have h1 : 1 / (512 * Real.sqrt N) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hsq])
    have h2 : ρ.ρ₀ i ≤ S.L ^ 2 * (ρ.ρ₀ i + ρ.ρ₁ i) := (le_add_of_nonneg_right hρ1).trans
      (le_mul_of_one_le_left (add_nonneg hρ0 hρ1) (one_le_pow₀ (by exact_mod_cast S.Lpos)))
    exact h2.trans ((hρ.small i).trans h1)
  have h20 : 0 ≤ ρ.ρ₂ i := mul_nonneg hρ.c_nonneg hρ0
  have h2a : 208 * ρ.ρ₂ i ≤ ρ.ρ₀ i := by
    have := mul_le_mul_of_nonneg_right hc1 hρ0
    unfold StepRadii.ρ₂; linarith only [this]
  have h2b : 208 * ρ.ρ₂ i ≤ ρ.ρ₁ i := by
    have h1 := mul_le_mul_of_nonneg_right hc2 hρ1
    have h2 := mul_le_mul_of_nonneg_left (hρ.ρ₀_le i) hρ.c_nonneg
    unfold StepRadii.ρ₂; linarith only [h1, h2]
  have hfac : 1 / 2 ≤ layerFactorPlus ρ.θ ρ.β i i := by
    unfold layerFactorPlus
    rw [layerFactor_self, mul_one, Nat.sub_self, pow_zero, mul_one]
    have h1 : 0 ≤ min (ρ.β * ρ.θ / 2) ((1 - ρ.θ) * (1 - ρ.β)) := le_min
      (div_nonneg (mul_nonneg hρ.β_nonneg (by linarith only [hρ.half_le])) zero_le_two)
      (mul_nonneg (by linarith only [hρ.lt_one]) (by linarith only [hρ.β_le]))
    linarith only [h1, hρ.half_le]
  have hd : ∀ {T r : ℝ}, 0 ≤ r → T ≤ r / 2 → T ≤ layerFactorPlus ρ.θ ρ.β i i * r := fun {T r} hr hT => by
    have := mul_le_mul_of_nonneg_right hfac hr
    linarith only [this, hT]
  have hJ1 : 0 ≤ ρ.ρ₀ i / ρ.CJ := div_nonneg hρ0 (zero_le_one.trans hρ.one_le_CJ)
  have hlay : ∀ {m : ℕ} {x : Fine}, InLayer S (fun _ => Set.univ) i m x → m = i := fun {m x} hx =>
    hx.le.antisymm (not_lt.1 fun hlt => hx.notMem hlt trivial)
  -- the field
  have hLip : Lip1 S X i (ρ.ρ₂ i) B := by
    refine ⟨fun ν x hx => (le_div_iff₀' hsi).1 ((supOn_le_iff (div_nonneg h20 hsi.le)).1 ((le_div_iff₀' hsi).2 h.form_sup) (ν, x) hx),
      fun μ ν x hx => ?_⟩
    have h1 : ‖Transports.gradU (aC S) (fun _ _ => 1) B (μ, ν) x‖ ≤ ρ.ρ₂ i / sp S.L S.k i ^ 2 :=
      (supOn_le_iff (div_nonneg h20 (sq_nonneg _))).1 ((le_div_iff₀' (pow_pos hsi 2)).2 h.form_grad) (μ, ν, x) hx
    rw [gradU_one] at h1
    exact (le_div_iff₀' (pow_pos hsi 2)).1 h1
  have hone : ∀ (μ ν : Fin 4) (x : Fine), ((plaq (1 : Cfg) μ ν x : GLN) : Mat) - 1 = 0 := fun μ ν x => by
    have h1 : plaq (1 : Cfg) μ ν x = 1 := SmallPlaquettes.plaq_triv μ ν x
    rw [h1, Units.val_one, sub_self]
  have hq0 : ∀ k : ℕ, 0 ≤ ρ.ρ₀ i / ρ.CJ / 2 / sp S.L S.k i ^ k := fun k => div_nonneg hJ0 (pow_pos hsi k).le
  refine
    { rep := fun μ x _ => rfl
      real_mem := fun _ _ => G.carrier.one_mem
      pair_mem := expMul_mem (aC S) hG (fun _ _ => G.complexified.one_mem) h.form_mem
      form_mem := fun μ x _ => h.form_mem μ x
      plaq_real := fun m x hx μ ν _ _ => ?_
      plaq_pair := fun m x hx μ ν _ hP => ?_
      form_sup := fun m x hx μ hb => ?_
      form_grad := fun m x hx μ ν hP => ?_
      K_mem := hK.K_mem
      ψ_mem := hK.ψ_mem
      p_mem := hK.p_mem
      K_skew := hK.K_skew
      second := hK.eq
      K_sup := fun m x hx μ ν hne hP => ?_
      K_holder := fun m x hx μ ν x' γ hne hbox hxx hd' hγ => ?_
      ψ_sup := fun m x hx hxX => ?_
      ψ_holder := fun m x hx x' γ hbox hxx hd' hγ => ?_
      p_sup := fun m x hx μ hI => ?_ } <;> obtain rfl := hlay hx
  · rw [hone, SupportCont.hs_zero]
    exact mul_nonneg (mul_nonneg (one_half_pos.le.trans hfac) hρ0) (sq_nonneg _)
  · refine (hs_plaq_exp_le h20 (by linarith only [h2a, hρle, h20]) hLip hP).trans (mul_le_mul_of_nonneg_right (hd hρ0 ?_) (sq_nonneg _))
    linarith only [h2a, h20]
  · exact hd hρ1 ((hLip.sup μ x hb).trans (by linarith only [h2b, h20]))
  · rw [show (1 : Cfg) = fun _ _ => 1 from rfl, gradU_one]
    exact hd hρ1 ((hLip.grad μ ν x hP).trans (by linarith only [h2b, h20]))
  · exact hd hJ1 ((le_div_iff₀' (pow_pos hsi 2)).1
      ((supOn_le_iff (hq0 2)).1 ((le_div_iff₀' (pow_pos hsi 2)).2 hK.K_sup) (μ, ν, x) ⟨hne, hP⟩))
  · exact hd hJ1 ((le_div_iff₀' (pow_pos hsi 2)).1
      ((holderNormOn_le_iff (hq0 2)).1 ((le_div_iff₀' (pow_pos hsi 2)).2 hK.K_holder) (μ, ν) x x' γ ⟨hne, hbox⟩ hxx hd' hγ))
  · exact hd hJ1 ((le_div_iff₀' (pow_pos hsi 2)).1 ((supOn_le_iff (hq0 2)).1 ((le_div_iff₀' (pow_pos hsi 2)).2 hK.ψ_sup) x hxX))
  · exact hd hJ1 ((le_div_iff₀' (pow_pos hsi 2)).1
      ((holderNormOn_le_iff (hq0 2)).1 ((le_div_iff₀' (pow_pos hsi 2)).2 hK.ψ_holder) () x x' γ hbox hxx hd' hγ))
  · exact hd hJ1 ((le_div_iff₀' (pow_pos hsi 3)).1 ((supOn_le_iff (hq0 3)).1 ((le_div_iff₀' (pow_pos hsi 3)).2 hK.p_sup) (μ, x) hI))

/-- The trivial pair on the torus at scale `k'` as a root; it is its own real point. -/
def trivialRoot (S : SeqDom) (N : ℕ) (k' : ℕ) : Root S N :=
  ⟨⟨k', fun _ => Set.univ, Set.univ, 1, 0, 1⟩, 1, ⟨k', fun _ => Set.univ, Set.univ, 1, 0, 1⟩, 1⟩

/-- **The formations contain the pairs with a free field over the trivial pair** if the trivial pair is a root. -/
theorem formed_free_trivial (hρ : ρ.IsValid N S.L) {𝓡 : Set (Root S N)} {k' : ℕ} (h𝓡 : trivialRoot S N k' ∈ 𝓡) {i : ℕ} (hi : i ≤ k')
    {X : Set Torus} {B J : Forms} (h : IsFreeField Q ρ i X 1 B J) :
    ∃ R, Formed Q ρ 𝓡 (trivialRoot S N k') false ⟨i, fun _ => Set.univ, X, expMul (aC S) B 1, J, 1⟩ R := by
  have hz : 0 ≤ ρ.ρ₂ i := mul_nonneg hρ.c_nonneg (hρ.ρ₀_nonneg i)
  have hA : ∀ W : GLN, Ad W (0 : Mat) = 0 := fun W => map_zero (RelativeAverage.AdL W)
  have h0 : IsFreeField Q ρ i X 1 0 0 :=
    { form_mem := fun _ _ => G.lie_subset_lieC G.zero_mem_lie
      form_sup := (mul_nonpos_of_nonneg_of_nonpos (Lattices.sp_pos S.Lpos i).le ((supOn_le_iff le_rfl).2 fun _ _ => by simp)).trans hz
      form_grad := (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        ((supOn_le_iff le_rfl).2 fun _ _ => by simp [Transports.gradU, Dfw, hA])).trans hz
      second := isOfSize_zero hG _ _ _ _ (div_nonneg (hρ.ρ₀_nonneg i) (zero_le_one.trans hρ.one_le_CJ)) }
  obtain ⟨hJ0, K, ψ, p, hK⟩ := isOfSize_zero hG Q.βd X (1 : Cfg) i (div_nonneg (div_nonneg (hρ.ρ₀_nonneg i) (zero_le_one.trans hρ.one_le_CJ)) zero_le_two)
  have h1 := h0.explicit_trivial hρ hJ0 hK
  rw [show expMul (aC S) (0 : Forms) 1 = 1 from expMul_zero' _ _] at h1
  have hb : ∀ Y : Set Torus, IsBelow (trivialRoot S N k').P i (fun _ => Set.univ) Y := fun Y =>
    ⟨hi, rfl, fun _ _ => Subset.rfl, fun _ _ => Subset.rfl, subset_univ _⟩
  have h2 := Formed.free (j := i) (Ω := fun _ => Set.univ) (X := X) h𝓡 (hb X)
    ⟨layerGauges_trivial (zero_le_one.trans Q.one_le_Br) fun l => mul_nonneg zero_le_one (hρ.ρ₀_nonneg l), _, _, _, _, h1⟩
    ⟨le_rfl, rfl, fun _ _ => Subset.rfl, fun _ _ => Subset.rfl, Subset.rfl⟩ h
  rw [DirectAction.move_eq_expMul] at h2
  exact ⟨_, h2⟩

/-! ### The pairs of the coordinates -/

/-- **The weights of the seminorm `𝒩_Z`** for the pairs with the radii `ρ`, for a term at scale `j`: `1/ρ_{2,j}`, `L²/ρ_{2,j+1}`,
`2L³C_J/ρ_{0,j+1}`, and `4L³C_J/ρ_{0,j+1}`. The free field is taken at the scale `j + 1`; the Core takes it at the scale `j + 2`. -/
def StepRadii.trivWeights (ρ : StepRadii) (L j : ℕ) : QWeights where
  w₁ := (1 / ρ.ρ₂ j).toNNReal
  w₂ := ((L : ℝ) ^ 2 / ρ.ρ₂ (j + 1)).toNNReal
  w₃ := (2 * (L : ℝ) ^ 3 * ρ.CJ / ρ.ρ₀ (j + 1)).toNNReal
  w₄ := (4 * (L : ℝ) ^ 3 * ρ.CJ / ρ.ρ₀ (j + 1)).toNNReal

/-- **The Hölder number of a `2`-form at the next scale**, for the trivial gauge field. -/
theorem Flat2.holder_succ {X : Set Torus} {j : ℕ} (hj : j + 1 ≤ S.k) {β h : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hh : 0 ≤ h)
    {K : Form2 N (SequenceAverages.N0 S)} (H : Flat2 S X j β h K) {μ ν : Fin 4} (hne : μ ≠ ν) {x x' : Fine}
    (hbox : pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X) (hxx : x ≠ x') (hd : Blocks.d1 x x' ≤ S.L ^ (j + 1)) :
    sp S.L S.k (j + 1) ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (j + 1)) ^ (-β) * ‖K μ ν x' - K μ ν x‖) ≤ 2 * (S.L : ℝ) ^ 3 * h := by
  have hq : 0 < sp S.L S.k j ^ 2 := pow_pos (Lattices.sp_pos S.Lpos j) 2
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (zero_lt_one.trans_le hL) j
  have hd0 : (0 : ℝ) < (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hxx
  have hr : 0 < (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j := div_pos hd0 hLj
  have hc : 0 ≤ h / sp S.L S.k j ^ 2 := div_nonneg hh hq.le
  -- the change of the unit in the weight
  have e1 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (j + 1)) ^ (-β) = (S.L : ℝ) ^ β * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) := by
    rw [pow_succ, ← div_div, Real.div_rpow hr.le (by linarith only [hL]), Real.rpow_neg (by linarith only [hL] : (0 : ℝ) ≤ S.L), div_inv_eq_mul,
      mul_comm]
  have h1 : (S.L : ℝ) ^ β ≤ S.L := by
    have := Real.rpow_le_rpow_of_exponent_le hL hβ1
    rwa [Real.rpow_one] at this
  -- the increment
  have h2 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖K μ ν x' - K μ ν x‖ ≤ 2 * (h / sp S.L S.k j ^ 2) := by
    rcases le_or_gt (Blocks.d1 x x') (S.L ^ j) with hle | hgt
    · have h3 := holder_trivial (γ := []) (H.holder μ ν hne) hbox hxx hle
      rw [hol_trivial, Ad_one] at h3
      linarith only [h3, hc]
    · have hP := plaqIn_of_box hj hbox hd
      have h4 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        ((one_le_div hLj).2 (by exact_mod_cast hgt.le)) (neg_nonpos.2 hβ0)
      have h5 := (le_div_iff₀' hq).2 (H.sup μ ν x hne hP.1)
      have h6 := (le_div_iff₀' hq).2 (H.sup μ ν x' hne hP.2)
      have h7 := norm_sub_le (K μ ν x') (K μ ν x)
      exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans (by linarith only [h5, h6, h7])
  have h8 := mul_le_mul h1 h2 (mul_nonneg (Real.rpow_nonneg hr.le _) (norm_nonneg _)) (by linarith only [hL])
  have h9 := mul_le_mul_of_nonneg_left h8 (mul_nonneg (sq_nonneg (S.L : ℝ)) hq.le)
  rw [e1, sp_succ]
  have e2 : (S.L : ℝ) ^ 2 * sp S.L S.k j ^ 2 * (S.L * (2 * (h / sp S.L S.k j ^ 2))) = 2 * (S.L : ℝ) ^ 3 * h := by
    rw [show (S.L : ℝ) ^ 2 * sp S.L S.k j ^ 2 * (S.L * (2 * (h / sp S.L S.k j ^ 2))) =
      2 * (S.L : ℝ) ^ 3 * (sp S.L S.k j ^ 2 * (h / sp S.L S.k j ^ 2)) by ring, mul_div_cancel₀ _ hq.ne']
  rw [e2] at h9
  refine le_of_eq_of_le ?_ h9
  ring

variable {j : ℕ}

/-- The bounds of the entries of `P` with `𝒩_Z(P) < 1`, in the units of the radii. -/
theorem quint_bounds {P : QCoord hG S} {X : Set Torus} (hρ : ρ.IsValid N S.L) (h0 : ∀ i, 0 < ρ.ρ₀ i) (hc : 0 < ρ.c)
    (hP : semZ hG S X j Q.βd (ρ.trivWeights S.L j) P < 1) :
    (Flat1 S X j Q.βd (ρ.ρ₂ j) (prA hG S P) ∧ Flat0 S X j Q.βd (ρ.ρ₂ j) (prψ hG S P)) ∧
      Lip1 S X j (ρ.ρ₂ (j + 1) / (S.L : ℝ) ^ 2) (prB hG S P) ∧
        (∀ μ x, IsInteriorBond S (fineSet S X) μ x →
          sp S.L S.k j ^ 3 * ‖prp hG S P μ x‖ ≤ ρ.ρ₀ (j + 1) / (2 * (S.L : ℝ) ^ 3 * ρ.CJ)) ∧
          Flat2 S X j Q.βd (ρ.ρ₀ (j + 1) / (4 * (S.L : ℝ) ^ 3 * ρ.CJ)) (prK hG S P) := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hCJ : 0 < ρ.CJ := zero_lt_one.trans_le hρ.one_le_CJ
  have h2 : ∀ i, 0 < ρ.ρ₂ i := fun i => mul_pos hc (h0 i)
  have key : ∀ {a b t : ℝ}, 0 < a → 0 < b → ((a / b).toNNReal : ℝ) * t ≤ 1 → t ≤ b / a := fun {a b t} ha hb h => by
    rw [Real.coe_toNNReal _ (div_pos ha hb).le, ← le_div_iff₀' (div_pos ha hb), one_div_div] at h
    exact h
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := semZ_le_iff.1 hP.le
  have b1 := key one_pos (h2 j) a1
  have b2 := key one_pos (h2 j) a2
  rw [div_one] at b1 b2
  exact ⟨⟨(sem1_le_iff (h2 j).le).1 b1, (sem0_le_iff (h2 j).le).1 b2⟩,
    (semB_le_iff (div_pos (h2 _) (pow_pos hL 2)).le).1 (key (pow_pos hL 2) (h2 _) a3),
    (semP_le_iff (div_pos (h0 _) (by positivity)).le).1 (key (by positivity) (h0 _) a4),
    (sem2_le_iff (div_pos (h0 _) (by positivity)).le).1 (key (by positivity) (h0 _) a5)⟩

/-- **The pair with the free field of a quintuple** `(𝔄, 𝐁, K, ψ, p)`: the field `𝐁` and the second entry `𝐉 = D^*K + p` over the trivial pair, at the scale
`j + 1`. It satisfies the explicit conditions with the radii `ρ⁺` and with the forms `𝐁`, `K`, `0`, `p`. -/
theorem quint_free {X : Set Torus} (hρ : ρ.IsValid N S.L) (h0 : ∀ i, 0 < ρ.ρ₀ i) (hc : 0 < ρ.c) (hj : j + 1 ≤ S.k) {B p : Forms}
    {K : Form2 N (SequenceAverages.N0 S)} (hBm : ∀ μ x, B μ x ∈ G.lieC) (hpm : ∀ μ x, p μ x ∈ G.lieC) (hKm : ∀ μ ν x, K μ ν x ∈ G.lieC)
    (hKs : ∀ μ ν x, K ν μ x = -K μ ν x) (hB : Lip1 S X j (ρ.ρ₂ (j + 1) / (S.L : ℝ) ^ 2) B)
    (hp : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → sp S.L S.k j ^ 3 * ‖p μ x‖ ≤ ρ.ρ₀ (j + 1) / (2 * (S.L : ℝ) ^ 3 * ρ.CJ))
    (hK : Flat2 S X j Q.βd (ρ.ρ₀ (j + 1) / (4 * (S.L : ℝ) ^ 3 * ρ.CJ)) K) :
    IsFreeField Q ρ (j + 1) X 1 B (fun μ x => p μ x + Ds2 (aC S) 1 K μ x) ∧
      ExplicitConditions S G Q.βd (fun _ => Set.univ) (j + 1) X (ρ.factor .large (j + 1)) ρ.ρ₀ ρ.ρ₁ ρ.CJ (expMul (aC S) B 1)
        (fun μ x => p μ x + Ds2 (aC S) 1 K μ x) 1 B K 0 p := by
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hCJ : 0 < ρ.CJ := zero_lt_one.trans_le hρ.one_le_CJ
  have hsi := Lattices.sp_pos (k := S.k) S.Lpos (j + 1)
  have h2 : ∀ i, 0 < ρ.ρ₂ i := fun i => mul_pos hc (h0 i)
  have hAd : ∀ W : GLN, Ad W (0 : Mat) = 0 := fun W => map_zero (RelativeAverage.AdL W)
  have hr : 0 < ρ.ρ₀ (j + 1) / ρ.CJ / 2 := div_pos (div_pos (h0 _) hCJ) two_pos
  have hD : DivergenceFormsOn S hG Q.βd X 1 (j + 1) (ρ.ρ₀ (j + 1) / ρ.CJ / 2) (fun μ x => p μ x + Ds2 (aC S) 1 K μ x) K 0 p := by
    refine
    { K_mem := fun μ ν x _ _ => hKm μ ν x
      ψ_mem := fun _ _ => G.lie_subset_lieC G.zero_mem_lie
      p_mem := fun _ _ _ => hpm _ _
      eq := fun μ x _ => ?_
      K_sup := ?_
      K_holder := ?_
      ψ_sup := ?_
      ψ_holder := ?_
      p_sup := ?_
      K_skew := fun μ ν x _ _ => ?_ }
    · have e0 : D0 (aC S) (1 : Cfg) 0 μ x = 0 := by simp [D0, Dfw, hAd]
      show p μ x + _ = _
      rw [e0, add_zero, add_comm]
    · rw [← le_div_iff₀' (pow_pos hsi 2)]
      refine (supOn_le_iff (div_pos hr (pow_pos hsi 2)).le).2 fun q hq => (le_div_iff₀' (pow_pos hsi 2)).2 ?_
      have h3 := mul_le_mul_of_nonneg_left (hK.sup q.1 q.2.1 q.2.2 hq.1 hq.2) (sq_nonneg (S.L : ℝ))
      have e1 : (S.L : ℝ) ^ 2 * (ρ.ρ₀ (j + 1) / (4 * (S.L : ℝ) ^ 3 * ρ.CJ)) = ρ.ρ₀ (j + 1) / ρ.CJ / 2 * (1 / (2 * S.L)) := by
        field_simp; ring
      have h4 : ρ.ρ₀ (j + 1) / ρ.CJ / 2 * (1 / (2 * (S.L : ℝ))) ≤ ρ.ρ₀ (j + 1) / ρ.CJ / 2 :=
        mul_le_of_le_one_right hr.le ((div_le_one (by positivity)).2 (by linarith only [hL1]))
      rw [e1] at h3
      rw [sp_succ, mul_pow, mul_assoc]
      exact h3.trans h4
    · rw [← le_div_iff₀' (pow_pos hsi 2)]
      refine (holderNormOn_le_iff (div_pos hr (pow_pos hsi 2)).le).2 fun q x x' γ hq hne hd _ => (le_div_iff₀' (pow_pos hsi 2)).2 ?_
      rw [hol_trivial, Ad_one]
      refine (hK.holder_succ hj Q.βd_pos.le Q.βd_lt_one.le (div_pos (h0 _) (by positivity)).le hq.1 hq.2 hne hd).trans (le_of_eq ?_)
      field_simp; ring
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ((supOn_le_iff le_rfl).2 fun _ _ => by simp)).trans hr.le
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        ((holderNormOn_le_iff le_rfl).2 fun _ _ _ _ _ _ _ _ => by simp [hAd])).trans hr.le
    · rw [← le_div_iff₀' (pow_pos hsi 3)]
      refine (supOn_le_iff (div_pos hr (pow_pos hsi 3)).le).2 fun q hq => (le_div_iff₀' (pow_pos hsi 3)).2 ?_
      have h3 := mul_le_mul_of_nonneg_left (hp q.1 q.2 hq) (pow_nonneg hL0.le 3)
      rw [sp_succ, mul_pow, mul_assoc]
      refine h3.trans (le_of_eq ?_)
      field_simp
    · exact hKs μ ν x
  have hfree : IsFreeField Q ρ (j + 1) X 1 B (fun μ x => p μ x + Ds2 (aC S) 1 K μ x) :=
    { form_mem := hBm
      form_sup := by
        rw [← le_div_iff₀' hsi]
        refine (supOn_le_iff (div_pos (h2 _) hsi).le).2 fun q hq => (le_div_iff₀' hsi).2 ?_
        have h3 := mul_le_mul_of_nonneg_left (hB.sup q.1 q.2 hq) hL0.le
        have h4 : (S.L : ℝ) * (ρ.ρ₂ (j + 1) / (S.L : ℝ) ^ 2) ≤ ρ.ρ₂ (j + 1) := by
          have e1 : (S.L : ℝ) * (ρ.ρ₂ (j + 1) / (S.L : ℝ) ^ 2) = ρ.ρ₂ (j + 1) / S.L := by field_simp
          rw [e1]; exact div_le_self (h2 _).le hL1
        rw [sp_succ, mul_assoc]
        exact h3.trans h4
      form_grad := by
        rw [← le_div_iff₀' (pow_pos hsi 2)]
        refine (supOn_le_iff (div_pos (h2 _) (pow_pos hsi 2)).le).2 fun q hq => (le_div_iff₀' (pow_pos hsi 2)).2 ?_
        rw [show (1 : Cfg) = fun _ _ => 1 from rfl, gradU_one]
        have h3 := mul_le_mul_of_nonneg_left (hB.grad q.1 q.2.1 q.2.2 hq) (sq_nonneg (S.L : ℝ))
        rw [mul_div_cancel₀ _ (pow_pos hL0 2).ne'] at h3
        rw [sp_succ, mul_pow, mul_assoc]
        exact h3
      second := IsOfSize.mono ⟨hr.le, _, _, _, hD⟩ (by linarith only [hr]) }
  exact ⟨hfree, hfree.explicit_trivial hρ hr.le hD⟩

omit [NeZero N] in
/-- The bounds of a `1`-form without the Hölder number hold on the segment. -/
theorem Lip1.segment {X : Set Torus} {i : ℕ} {h : ℝ} {B : Forms} (hB : Lip1 S X i h B) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    Lip1 S X i h fun μ x => matLine (B μ x) (y * Complex.I) := by
  refine ⟨fun ν x hx => (mul_le_mul_of_nonneg_left (norm_matLine_segment _ hy) (Lattices.sp_pos S.Lpos i).le).trans (hB.sup ν x hx),
    fun μ ν x hx => (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans (hB.grad μ ν x hx)⟩
  have e : dF S (fun μ x => matLine (B μ x) (y * Complex.I)) μ ν x = matLine (dF S B μ ν x) (y * Complex.I) := by
    show (aC S)⁻¹ • (matLine (B ν (x + unit _ μ)) (y * Complex.I) - matLine (B ν x) (y * Complex.I)) =
      matLine ((aC S)⁻¹ • (B ν (x + unit _ μ) - B ν x)) (y * Complex.I)
    rw [show (aC S)⁻¹ = (((a0 S)⁻¹ : ℝ) : ℂ) from (Complex.ofReal_inv _).symm, matLine_realSmul, matLine_sub]
  rw [e]
  exact norm_matLine_segment _ hy

omit [NeZero N] in
/-- The bounds of a `2`-form hold on the segment. -/
theorem Flat2.segment {X : Set Torus} {i : ℕ} {β h : ℝ} {K : Form2 N (SequenceAverages.N0 S)} (hK : Flat2 S X i β h K) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) : Flat2 S X i β h fun μ ν x => matLine (K μ ν x) (y * Complex.I) :=
  ⟨fun μ ν x hne hx => (mul_le_mul_of_nonneg_left (norm_matLine_segment _ hy) (sq_nonneg _)).trans (hK.sup μ ν x hne hx),
    fun μ ν hne x x' hb hx hd => by
      rw [← matLine_sub]
      exact (norm_matLine_segment _ hy).trans (hK.holder μ ν hne x x' hb hx hd)⟩

/-- **The pair with the free field is joined to real pairs within `𝔈_{j+1}(X; ρ)`**, for the sequence of the whole torus, if the trivial pair is a root. -/
theorem joined_free {X : Set Torus} (hComplex : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N S.L) (h0 : ∀ i, 0 < ρ.ρ₀ i) (hc : 0 < ρ.c)
    (hj : j + 1 ≤ S.k) {𝓡 : Set (Root S N)} {k' : ℕ} (h𝓡 : trivialRoot S N k' ∈ 𝓡) (hk' : j + 1 ≤ k') {B p : Forms}
    {K : Form2 N (SequenceAverages.N0 S)} (hBm : ∀ μ x, B μ x ∈ G.lieC) (hpm : ∀ μ x, p μ x ∈ G.lieC) (hKm : ∀ μ ν x, K μ ν x ∈ G.lieC)
    (hKs : ∀ μ ν x, K ν μ x = -K μ ν x) (hB : Lip1 S X j (ρ.ρ₂ (j + 1) / (S.L : ℝ) ^ 2) B)
    (hp : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → sp S.L S.k j ^ 3 * ‖p μ x‖ ≤ ρ.ρ₀ (j + 1) / (2 * (S.L : ℝ) ^ 3 * ρ.CJ))
    (hK : Flat2 S X j Q.βd (ρ.ρ₀ (j + 1) / (4 * (S.L : ℝ) ^ 3 * ρ.CJ)) K) :
    JoinedToReal G (formedSet Q ρ 𝓡 .large)
      (⟨j + 1, fun _ => Set.univ, X, expMul (aC S) B 1, fun μ x => p μ x + Ds2 (aC S) 1 K μ x, 1⟩, ⟨B, K, 0, p, 0⟩) := by
  have hone : ∀ (μ : Fin 4) (x : Fine), (1 : Cfg) μ x ∈ G.carrier := fun _ _ => G.carrier.one_mem
  have hl : ∀ (M : Mat) (z : ℂ), AnalyticAt ℂ (fun z => matLine M z) z := fun M z => analyticAt_matLine _ analyticAt_id
  have hs : ∀ y ∈ Icc (-1 : ℝ) 1, ((⟨j + 1, fun _ => Set.univ, X, expMul (aC S) (fun μ x => matLine (B μ x) (y * Complex.I)) 1,
      fun μ x => matLine (p μ x) (y * Complex.I) + Ds2 (aC S) 1 (fun μ ν x => matLine (K μ ν x) (y * Complex.I)) μ x, 1⟩ : PairData S N),
        (⟨fun μ x => matLine (B μ x) (y * Complex.I), fun μ ν x => matLine (K μ ν x) (y * Complex.I), 0, fun μ x => matLine (p μ x) (y * Complex.I), 0⟩ :
          BaseForms N S)) ∈ formedSet Q ρ 𝓡 .large := fun y hy => by
    obtain ⟨h1, h2⟩ := quint_free (Q := Q) hρ h0 hc hj (fun μ x => matLine_mem hG (hBm μ x) (y * Complex.I)) (fun μ x => matLine_mem hG (hpm μ x) (y * Complex.I))
      (fun μ ν x => matLine_mem hG (hKm μ ν x) (y * Complex.I)) (fun μ ν x => by rw [hKs μ ν x, matLine_neg]) (hB.segment hy)
      (fun μ x hx => (mul_le_mul_of_nonneg_left (norm_matLine_segment _ hy) (pow_pos (Lattices.sp_pos S.Lpos j) 3).le).trans (hp μ x hx)) (hK.segment hy)
    obtain ⟨R, hR⟩ := formed_free_trivial hρ h𝓡 hk' h1
    have h3 := (h2.of_gauge hComplex (fun i hi => hρ.factor_mul_nonneg .large hi (hρ.ρ₁_nonneg i)) fun _ _ _ => rfl).zero_second fun i hi =>
      hρ.factor_mul_nonneg .large hi (div_nonneg (hρ.ρ₀_nonneg i) (zero_le_one.trans hρ.one_le_CJ))
    refine ⟨⟨_, _, R, ⟨hR, ⟨layerGauges_trivial (zero_le_one.trans Q.one_le_Br) fun l => mul_nonneg zero_le_one (hρ.ρ₀_nonneg l), _, _, _, _, h2⟩, 0, 0, 0, ?_⟩, Root.hasBaseForm_zero hρ rfl rfl (isLayerRegular_one hρ.one_le_Kreg (fun l => mul_nonneg (by norm_num) (hρ.reg_nonneg l)) rfl)⟩, h2⟩
    show ExplicitConditions S G Q.βd _ _ X _ ρ.ρ₀ ρ.ρ₁ ρ.CJ 1 (current (aC S) hG 1) 1 0 0 0 0
    rw [current_one]
    exact h3
  refine ⟨fun z => ⟨j + 1, fun _ => Set.univ, X, expMul (aC S) (fun μ x => matLine (B μ x) z) 1,
    fun μ x => matLine (p μ x) z + Ds2 (aC S) 1 (fun μ ν x => matLine (K μ ν x) z) μ x, 1⟩,
    fun z => ⟨fun μ x => matLine (B μ x) z, fun μ ν x => matLine (K μ ν x) z, 0, fun μ x => matLine (p μ x) z, 0⟩, ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun y _ => ⟨?_, fun μ x => ?_, ⟨fun _ _ _ => hl _ _, fun _ _ _ _ _ => hl _ _, fun _ _ => analyticAt_const, fun _ _ _ => hl _ _, fun _ _ _ => analyticAt_const⟩⟩,
    Filter.Eventually.of_forall fun r => ⟨fun μ x => ⟨?_, ?_⟩, ⟨fun _ _ _ => matLine_real hG (hBm _ _) r, fun _ _ _ _ _ => matLine_real hG (hKm _ _ _) r,
      fun _ _ => G.zero_mem_lie, fun _ _ _ => matLine_real hG (hpm _ _) r, fun _ _ _ => G.zero_mem_lie⟩⟩, hs⟩
  · simp only [matLine_I hG (hBm _ _), matLine_I hG (hpm _ _), matLine_I hG (hKm _ _ _)]
  · simp only [matLine_I hG (hBm _ _), matLine_I hG (hpm _ _), matLine_I hG (hKm _ _ _)]
  · exact expMul_family_analyticAt (aC S) (fun _ => (1 : Cfg)) (fun z μ x => matLine (B μ x) z) (fun _ _ => analyticAt_const) fun _ _ => hl _ _
  · exact (hl _ _).add (Ds2_family_analyticAt (aC S) (fun _ => (1 : Cfg)) (fun z μ ν x => matLine (K μ ν x) z) (fun _ _ => analyticAt_const) (fun _ _ _ => hl _ _) μ x)
  · exact expMul_mem_carrier (a0 S) (fun μ x => matLine_real hG (hBm μ x) r) hone μ x
  · exact hG.add_mem _ (matLine_real hG (hpm μ x) r) _ (Ds2_mem_lie hG hone (fun μ ν x => matLine_real hG (hKm μ ν x) r) μ x)

/-- **`lem:trivial-coordinates`(i)**: the pair of a quintuple `P` with `𝒩_X(P) < 1` is joined to real pairs within `𝔈_j(X; θρ)`. -/
theorem joined_quint {P : QCoord hG S} {X : Set Torus} (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ S.L) (hM : 1 ≤ S.mM) (hρ : ρ.IsValid N S.L)
    (h0 : ∀ i, 0 < ρ.ρ₀ i) (hc : 0 < ρ.c) (hj : j + 1 ≤ S.k) {𝓡 : Set (Root S N)} {k' : ℕ} (h𝓡 : trivialRoot S N k' ∈ 𝓡) (hk' : j + 1 ≤ k')
    {Ω : ℕ → Set Torus} (hΩ : Ω 0 = Set.univ) (hanti : ∀ i < j, Ω (i + 1) ⊆ Ω i) (hP : semZ hG S X j Q.βd (ρ.trivWeights S.L j) P < 1) :
    ∃ F, JoinedToReal G (formedSet Q ρ 𝓡 .strict) (⟨j, Ω, X, P.toQuint.cfg (aC S), P.toQuint.second (aC S) hG, 1⟩, F) := by
  have h2 : ∀ i, 0 < ρ.ρ₂ i := fun i => mul_pos hc (h0 i)
  obtain ⟨⟨hA, hψ⟩, hB, hp, hK⟩ := quint_bounds hρ h0 hc hP
  have hm : ∀ i, evQ hG S i P ∈ G.lieC := fun i => (P i).2
  have hKm : ∀ μ ν x, prK hG S P μ ν x ∈ G.lieC := fun μ ν x =>
    (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem (hm _) (hm _))
  have hKs : ∀ μ ν x, prK hG S P ν μ x = -prK hG S P μ ν x := fun μ ν x => by
    have e0 : ∀ μ ν : Fin 4, prK hG S P μ ν x = (1 / 2 : ℂ) • (evQ hG S (Sum.inr (Sum.inr (Sum.inl (μ, ν, x)))) P -
        evQ hG S (Sum.inr (Sum.inr (Sum.inl (ν, μ, x)))) P) := fun _ _ => rfl
    rw [e0 ν μ, e0 μ ν, ← smul_neg, neg_sub]
  -- the move with the field `𝔄` and the function `ψ` over the pair with the free field
  have hbase := joined_free (Q := Q) (B := prB hG S P) (p := prp hG S P) hComplex hρ h0 hc hj h𝓡 hk' (fun _ _ => hm _) (fun _ _ => hm _) hKm hKs hB hp hK
  have hmove : IsMoveField Q j X 1 (ρ.ρ₂ j) (prA hG S P) (prψ hG S P) :=
    { form_mem := fun _ _ => hm _
      fun_mem := fun _ => hm _
      form := (flat1_iff (h2 j).le).1 hA
      fun_sup := (hψ.numbers (h2 j).le).1
      fun_holder := (hψ.numbers (h2 j).le).2 }
  have h5 := hbase.move_formedSet hComplex hL hM hρ ⟨rfl, fun _ _ _ _ _ _ => trivial⟩ hj rfl le_rfl (Ω := Ω) (X := X)
    ⟨Nat.le_succ j, hΩ, hanti, fun _ _ => subset_univ _, Subset.rfl⟩
    (layerGauges_trivial (zero_le_one.trans Q.one_le_Br) fun i => mul_nonneg (by linarith only [hρ.half_le]) (hρ.ρ₀_nonneg i)) hmove
  have e1 : MovedPlaquette.move (expMul (aC S) (prB hG S P) 1) (prA hG S P) (a0 S) = P.toQuint.cfg (aC S) :=
    DirectAction.move_eq_expMul _ _ _
  have e2 : movedSecond S hG (expMul (aC S) (prB hG S P) 1) (fun μ x => prp hG S P μ x + Ds2 (aC S) 1 (prK hG S P) μ x) (prA hG S P) (prψ hG S P) =
      P.toQuint.second (aC S) hG := by
    funext μ x
    rw [movedSecond_eq]
    exact (fun a d e f => by abel : ∀ a d e f : Mat, a + d + (e - f) = a + e - f + d) _ _ _ _
  have e3 : (⟨j + 1, fun _ => Set.univ, X, expMul (aC S) (prB hG S P) 1, fun μ x => prp hG S P μ x + Ds2 (aC S) 1 (prK hG S P) μ x, 1⟩ :
      PairData S N).move hG j Ω X (prA hG S P) (prψ hG S P) = ⟨j, Ω, X, P.toQuint.cfg (aC S), P.toQuint.second (aC S) hG, 1⟩ := by
    unfold PairData.move
    rw [e1, e2]
  exact ⟨_, e3 ▸ h5⟩

end Explicit

end CoreLean.WilsonLoop

end
