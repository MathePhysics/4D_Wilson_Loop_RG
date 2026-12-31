module

public import CoreLean.WilsonLoop.Core.OpenStepClass
public import CoreLean.WilsonLoop.Core.StepArgJoined

@[expose] public section

/-!
# The class of the second family at the pairs of the sets of a step

Core, `cor:sets-second-family`: the restriction of a pair of `𝔈_{n+1}(·; ρ)` to an interior domain of a scale `j ≤ n` is a pair of `𝔈_j(X; θρ)`, hence a root of the third form of
`𝔈°_j(X; θρ̄)`, if the radii `ρ_{l,j}` are at most `ρ̄_l/4`. So it is a base of the moves, and it belongs to the class of the arguments of the second family.

* `moveArgs_setDomains`, `pairClass_setDomains`: the classes read the lattice only, not the domains of the sequence.
* `JoinedToReal.isMoveBase_third`: the restriction of a joined pair is a base of the moves.
-/

open Set Filter Topology Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

section Domains

variable {R' : ℕ} {hR' : 1 ≤ R'} {Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {h0 : Ω' 0 = univ} {h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j} {h2 : ∀ j, S.k < j → Ω' j = ∅}
  {h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c}
  {h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))}

set_option hygiene false in
local notation "S'" => setDomains S R' hR' Ω' h0 h1 h2 h3 h4

/-- **The moves over a pair read the lattice only**, not the domains of the sequence. -/
theorem moveArgs_setDomains (Q : PairSetting hG S) (Q' : PairSetting hG (S')) (hβ : Q'.βd = Q.βd) (m : ℕ) (h : ℝ) (𝒪 : RealPairSets S N) :
    (moveArgs (S := S') Q' m h 𝒪 : RealPairSets S N) = moveArgs Q m h 𝒪 := by
  funext X
  ext p
  constructor
  · intro hp A ψ hA
    exact hp A ψ ⟨hA.form_mem, hA.fun_mem, hβ ▸ ⟨hA.form.sup, hA.form.grad, hA.form.holder⟩, hA.fun_sup, hβ ▸ hA.fun_holder⟩
  · intro hp A ψ hA
    exact hp A ψ ⟨hA.form_mem, hA.fun_mem, hβ ▸ ⟨hA.form.sup, hA.form.grad, hA.form.holder⟩, hA.fun_sup, hβ ▸ hA.fun_holder⟩

/-- **The classes of the recursion read the lattice only.** -/
theorem pairClass_setDomains (Q : PairSetting hG S) (Q' : PairSetting hG (S')) (hβ : Q'.βd = Q.βd) (h : ℝ) (𝒟 : ℕ → RealPairSets S N) (m : ℕ) :
    (pairClass (S := S') Q' h 𝒟 m : RealPairSets S N) = pairClass Q h 𝒟 m := by
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    have key : ∀ j < m, (moveArgs (S := S') Q' j h (pairClass (S := S') Q' h 𝒟 j) : RealPairSets S N) = moveArgs Q j h (pairClass Q h 𝒟 j) := fun j hj =>
      (congrArg (fun 𝒪 : RealPairSets S N => (moveArgs (S := S') Q' j h 𝒪 : RealPairSets S N)) (IH j hj)).trans (moveArgs_setDomains Q Q' hβ j h _)
    funext X
    ext p
    refine (mem_pairClass (S := S')).trans (Iff.trans ?_ mem_pairClass.symm)
    refine and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun hj => forall_congr' fun _ => forall_congr' fun Y => forall_congr' fun _ => forall_congr' fun _ => ?_)
    exact iff_of_eq (congrArg (fun 𝒪 : RealPairSets S N => (restrictPairTo S X Y p.1, restrictRealTo S X Y p.2) ∈ 𝒪 Y) (key j hj))

end Domains

variable {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root S N)}

/-- **The restriction of a joined pair of a step to an interior domain of a lower scale is a base of the moves** (Core, `cor:sets-second-family`): a root of the third form. -/
theorem JoinedToReal.isMoveBase_third (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) {P : PairData S N} {F : BaseForms N S} (h : JoinedToReal G (formedSet Q ρ 𝓡 .large) (P, F))
    (hsep : P.IsSeparated) {j : ℕ} (hj : j < P.j) {X : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ P.X)
    (hint : ∀ x ∈ X, ∀ z, dist x z ≤ 20 * ((S.L : ℝ) ^ S.mM * sp S.L S.k j) → z ∈ P.Ω j)
    (hg : LayerGauges S G Q.Br P.Ω j X (fun i => ρ.θ * ρ.ρ₀ i) P.U) (hr₀ : ∀ i ≤ j, 4 * ρ.ρ₀ i ≤ r₀) (hr₁ : ∀ i ≤ j, 4 * ρ.ρ₁ i ≤ r₁) :
    IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ j X (P.restrict j P.Ω X) := by
  refine .root F (h.restrict hX fun p' hp' e1 e2 e3 e4 => ?_)
  obtain ⟨⟨j', Ω', X', Ub', J', U'⟩, F'⟩ := p'
  dsimp only at e1 e2 e3 e4
  subst e1 e2 e3 e4
  obtain ⟨⟨r, tw, R, hin, hBf⟩, hE⟩ := hp'
  have hθ : 0 ≤ ρ.θ := by linarith only [hρ.half_le]
  have hCJ := hρ.one_le_CJ
  have hbel := hin.formed.shape.2.1
  have hanti : ∀ i < j, P.Ω (i + 1) ⊆ P.Ω i := fun i hi => hbel.anti i (hi.trans hj)
  have hb : IsBelow (⟨P.j, P.Ω, P.X, Ub', J', P.U⟩ : PairData S N) j P.Ω X := ⟨hj.le, hbel.zero, hanti, fun _ _ => subset_rfl, hX⟩
  have hsize : lowerSize P.j j .large = .strict := ite_eq_left hj
  have hBr : ∀ (B : CoverBox) i, 0 ≤ (B.side : ℝ) * a0 S / sp S.L S.k i * Q.Br := fun B i =>
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (a0_pos _).le) (Lattices.sp_pos S.Lpos _).le) (zero_le_one.trans Q.one_le_Br)
  have hmono : ∀ {r' : ℕ → ℝ}, (∀ i ≤ j, ρ.θ * ρ.ρ₀ i ≤ r' i) → LayerGauges S G Q.Br P.Ω j X r' P.U := fun hr' =>
    ⟨fun i hi B hB => (hg.box_class i hi B hB).mono_const (mul_le_mul_of_nonneg_left (hr' i hi.le) (hBr B i)),
      fun B hB hB' => (hg.box_top B hB hB').mono_const (mul_le_mul_of_nonneg_left (hr' j le_rfl) (hBr B j))⟩
  obtain ⟨-, A', K, ψ, p, hq⟩ := hin.explicit
  have hq₁ := hq.restrict_scale hL Q.βd_pos.le hρ hj.le hbel.zero hbel.anti hb.seq hX
  have hE₁ := hE.restrict_scale hL Q.βd_pos.le hρ hj.le hbel.zero hbel.anti hb.seq hX
  have hW := BaseCurrent.large (P := (⟨j, P.Ω, X, Ub', J', P.U⟩ : PairData S N)) hρ hbel.zero hanti (baseCurrent_restrict hL hρ hbel.zero hbel.anti hin.base hb Ub' J')
  rw [hsize] at hq₁ hE₁
  have key : ∀ {t t' : ℕ → ℝ}, (∀ i ≤ j, t i ≤ t' i) → LayerLe (S := S) P.Ω P.Ω j j X t t' := fun {t t'} ht x _ l m hl hm => by
    obtain rfl := (inLayer_le le_rfl hanti (fun _ _ => subset_rfl) hl hm).antisymm (inLayer_le le_rfl hanti (fun _ _ => subset_rfl) hm hl)
    exact ⟨le_rfl, fun k _ T _ hT => hT.trans (ht l hl.le)⟩
  have hf : ∀ i ≤ j, 0 ≤ ρ.factor .strict j i ∧ ρ.factor .strict j i ≤ 1 := fun i hi =>
    ⟨by linarith only [(hρ.factor_mem .strict hi).1], (hρ.factor_mem .strict hi).2⟩
  have k₀ : ∀ i ≤ j, ρ.factor .strict j i * ρ.ρ₀ i ≤ 1 / 4 * r₀ := fun i hi => by
    have h1 := mul_le_of_le_one_left (hρ.ρ₀_nonneg i) (hf i hi).2
    linarith only [h1, hr₀ i hi]
  have k₁ : ∀ i ≤ j, ρ.factor .strict j i * ρ.ρ₁ i ≤ 1 / 4 * r₁ := fun i hi => by
    have h1 := mul_le_of_le_one_left (hρ.ρ₁_nonneg i) (hf i hi).2
    linarith only [h1, hr₁ i hi]
  have hBf' : r.HasBaseForm Q.βd (ρ.const r₀ r₁ c) .large hG ((⟨j, P.Ω, X, Ub', J', P.U⟩ : PairData S N), F') := by
    have h1 : r.HasBaseForm Q.βd ρ .strict hG ((⟨j, P.Ω, X, Ub', J', P.U⟩ : PairData S N), F') := hBf.lower Q.βd_pos.le hL hρ hbel.zero hbel.anti hj (fun _ _ => subset_rfl) hX rfl rfl rfl
    have hβ₀ : 0 ≤ Q.βd := Q.βd_pos.le
    have hβ : 0 ≤ (1 + Q.βd) / 2 := by linarith only [hβ₀]
    refine ⟨IsBaseForm.restrict h1.form hβ hbel.zero subset_rfl (key fun i hi => ?_), h1.regular.mono fun i _ => mul_le_mul_of_nonneg_right (hρ.le_large .strict j i) (hρ.reg_nonneg i)⟩
    exact mul_le_mul (hρ.le_large .strict j i) (show ρ.ρ₁ i ≤ r₁ by linarith only [hr₁ i hi, hρ.ρ₁_nonneg i]) (hρ.ρ₁_nonneg i) ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans (hρ.factor_mem .large hi).1)
  exact
    { root := .third r tw _ ⟨hin.formed.restrict hb, ⟨hmono fun i _ => mul_le_mul_of_nonneg_right hρ.lt_one.le (hρ.ρ₀_nonneg i), A', K, ψ, p,
          hq₁.mono Q.βd_pos.le hbel.zero hanti (fun i _ => hρ.le_large .strict j i) hρ.ρ₀_nonneg hρ.ρ₁_nonneg (zero_le_one.trans hCJ)⟩, hW⟩ hBf'
      gauges := hmono fun i hi => mul_le_mul_of_nonneg_left (by linarith only [hr₀ i hi, hρ.ρ₀_nonneg i]) hθ
      forms := hE₁.restrict Q.βd_pos.le hbel.zero subset_rfl (key k₀) (key k₁) (key fun i hi => by
        rw [← mul_div_assoc, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (k₀ i hi) (zero_le_one.trans hCJ))
      interior := hint
      separated := ⟨hsep.zero, fun i hi => hsep.sep i (hi.trans hj)⟩
      scale := rfl
      set := rfl }

end CoreLean.WilsonLoop

end
