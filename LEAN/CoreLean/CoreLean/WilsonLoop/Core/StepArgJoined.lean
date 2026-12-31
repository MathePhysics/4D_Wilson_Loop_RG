module

public import CoreLean.WilsonLoop.Core.StepArgEdge
public import CoreLean.WilsonLoop.Core.JoinedReal
public import CoreLean.WilsonLoop.Core.BoundaryMoveGauge
public import CoreLean.LAVIs
public import CoreLean.StepFullSeq

@[expose] public section

/-!
# The joined pairs have representatives with the bounds of a step's argument

Core, `lem:gauge-margin`, last statement, and `cor:step-argument-admissible`, used in the proof of `thm:step-density`(iii): the domain of a new boundary term contains the
pairs of `𝔈_{n+1}(X; θρ)` at every rotation and every boundary field. The criterion for the domain asks for the transforms of the arguments by `G` and for their conjugates.
The gauge field of the pair is regular on a margin about its domain (`IsRegularIn`); the conditions on the forms hold on the domain only.

* `setDomains`: a sequence with other domains and another separation. The pairs are those of a later step, whose sequence has further domains, and the bounds of a step's
  argument refer to the sequence of the step; `ExplicitConditions.of_setDomains`: the explicit conditions read the label of the pair and the lattice only.
* `RepArgs.gaugeBy`, `RepArgs.Represents.gaugeBy`, `IsStepArg.gauge`: the transforms by `G` of a representative and of the bounds.
* `exists_represents_of_formed`: a formed pair of a later step has a representative with the bounds of a step's argument, and so have its transforms.
-/

open Set

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete

section General

variable {N n j : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N} {Y W : Finset (Site n)} {a : ℂ} {x : RepArgs N n j} {t t' : BdArgs N n j Y}
  {Rb : Fin j → Set (Fin 4 × Site n)}

/-- **The transform of a representative** by a gauge transformation. -/
def RepArgs.gaugeBy (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (x : RepArgs N n j) : RepArgs N n j :=
  ⟨x.U.gauge u, AdF1 u x.A, AdF2 u x.K, AdF0 u x.ψ, AdF1 u x.p, u * x.r, adForms u x.h⟩

/-- **The transform of a representative represents the transform of the arguments.** -/
theorem RepArgs.Represents.gaugeBy (hG : G.LieInput) (hc : G.carrier ≤ G.complexified) (h : x.Represents G a W t) {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ z, u z ∈ G.carrier) : (x.gaugeBy u).Represents G a W (t.gauge u) where
  U_mem μ z := G.carrier.mul_mem (G.carrier.mul_mem (hu z) (h.U_mem μ z)) (G.carrier.inv_mem (hu _))
  A_mem μ z := GaugeGroup.Ad_mem_lieC hG (hc (hu z)) (h.A_mem μ z)
  K_mem μ ν z := GaugeGroup.Ad_mem_lieC hG (hc (hu z)) (h.K_mem μ ν z)
  ψ_mem z := GaugeGroup.Ad_mem_lieC hG (hc (hu z)) (h.ψ_mem z)
  p_mem μ z := GaugeGroup.Ad_mem_lieC hG (hc (hu z)) (h.p_mem μ z)
  skew μ ν z := by
    show Ad (u z) (x.K ν μ z) = -Ad (u z) (x.K μ ν z)
    rw [h.skew μ ν z]
    unfold Ad
    rw [mul_neg, neg_mul]
  small b hb := by
    show ‖a • Ad (u b.2) (x.A b.1 b.2)‖ < 1 / 1024
    rw [← Ad_smul, GaugeGroup.opNorm_Ad (hu b.2)]
    exact h.small b hb
  eq_U b hb := by
    have e : a • AdF1 u x.A = RelativeAverage.AdF u (a • x.A) := funext fun μ => funext fun z => (Ad_smul _ _ _).symm
    show u _ * t.1.U b * (u _)⁻¹ = AverageHolo.moveC (x.U.gauge u) (a • AdF1 u x.A) b.1.1 b.1.2
    rw [h.eq_U b hb, e, RelativeAverage.moveC_gauge]
    rfl
  eq_J b hb hb' := by
    show Ad (u b.1.2) (t.1.J b) = (Ds2 a (x.U.gauge u) (AdF2 u x.K) + D0 a (x.U.gauge u) (AdF0 u x.ψ) + AdF1 u x.p) b.1.1 b.1.2
    rw [h.eq_J b hb hb', Ds2_gauge, D0_gauge]
    show Ad _ (_ + _ + _) = Ad _ _ + Ad _ _ + Ad _ _
    unfold Ad
    rw [mul_add, mul_add, add_mul, add_mul]
  eq_r := congrArg (u * ·) h.eq_r
  eq_h := congrArg (adForms u) h.eq_h

/-- **A representative of arguments represents those which agree with them** where a term reads them, with their rotation and boundary field. -/
theorem RepArgs.Represents.congr (h : x.Represents G a W t) (e : BdArgs.Agree W Rb t t') :
    RepArgs.Represents G a W ⟨x.U, x.A, x.K, x.ψ, x.p, t'.2.1, t'.2.2⟩ t' where
  U_mem := h.U_mem
  A_mem := h.A_mem
  K_mem := h.K_mem
  ψ_mem := h.ψ_mem
  p_mem := h.p_mem
  skew := h.skew
  small := h.small
  eq_U b hb := (e.U b hb).symm.trans (h.eq_U b hb)
  eq_J b hb hb' := (e.J b hb hb').symm.trans (h.eq_J b hb hb')
  eq_r := rfl
  eq_h := rfl

end General

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}

/-- **The bounds of a step's argument are invariant under `G`.** -/
theorem IsStepArg.gauge {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ : ℝ} {U : Config N (SequenceAverages.N0 S)} {A' p : Form1 N (SequenceAverages.N0 S)}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} (h : IsStepArg hG S Yt Ys βd t n' γ₀ U A' K ψ p)
    {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) :
    IsStepArg hG S Yt Ys βd t n' γ₀ (U.gauge u) (AdF1 u A') (AdF2 u K) (AdF0 u ψ) (AdF1 u p) where
  plaq μ ν x hμ hx := by
    have e : (((CoreLean.plaq (U.gauge u) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) =
        Ad (u x) (((CoreLean.plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
      rw [plaq_gauge]
      simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e, GaugeGroup.hs_Ad (hu x)]
    exact h.plaq μ ν x hμ hx
  current μ x hx := by
    rw [current_gauge_of_mem_carrier (aC S) hG U hu]
    change _ * ‖Ad (u x) _‖ ≤ _
    rw [GaugeGroup.opNorm_Ad (hu x)]
    exact h.current μ x hx
  vector := formBoundOn_gauge hu h.vector
  second := localSizeAt_gauge hu h.second

/-- **The sequence with other domains** `Ω'` and another separation `R'`. -/
def setDomains (S : SeqDom) (R' : ℕ) (hR' : 1 ≤ R') (Ω' : ℕ → Set (Tor (ellT S.L S.mT))) (h0 : Ω' 0 = univ) (h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j) (h2 : ∀ j, S.k < j → Ω' j = ∅)
    (h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
      C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c)
    (h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))) : SeqDom :=
  { S with R := R', one_le_R := hR', Ω := Ω', Ω_zero := h0, Ω_succ := h1, Ω_top := h2, cubes := h3, sep := h4 }

variable {R' : ℕ} {hR' : 1 ≤ R'} {Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {h0 : Ω' 0 = univ} {h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j} {h2 : ∀ j, S.k < j → Ω' j = ∅}
  {h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c}
  {h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))}

set_option hygiene false in
local notation "S'" => setDomains S R' hR' Ω' h0 h1 h2 h3 h4

/-- **The explicit conditions read the label of the pair and the lattice only**, not the domains of the sequence. -/
theorem ExplicitConditions.of_setDomains {βd CJ : ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {d ρ₀ ρ₁ : ℕ → ℝ}
    {Ub U : Config N (SequenceAverages.N0 S)} {J A' p : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    (h : ExplicitConditions (S') G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A' K ψ p) : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A' K ψ p where
  rep := h.rep
  real_mem := h.real_mem
  pair_mem := h.pair_mem
  form_mem := h.form_mem
  plaq_real i x hi := h.plaq_real i x ⟨hi.le, hi.mem, hi.notMem⟩
  plaq_pair i x hi := h.plaq_pair i x ⟨hi.le, hi.mem, hi.notMem⟩
  form_sup i x hi := h.form_sup i x ⟨hi.le, hi.mem, hi.notMem⟩
  form_grad i x hi := h.form_grad i x ⟨hi.le, hi.mem, hi.notMem⟩
  K_mem := h.K_mem
  ψ_mem := h.ψ_mem
  p_mem := h.p_mem
  K_skew := h.K_skew
  second := h.second
  K_sup i x hi := h.K_sup i x ⟨hi.le, hi.mem, hi.notMem⟩
  K_holder i x hi := h.K_holder i x ⟨hi.le, hi.mem, hi.notMem⟩
  ψ_sup i x hi := h.ψ_sup i x ⟨hi.le, hi.mem, hi.notMem⟩
  ψ_holder i x hi := h.ψ_holder i x ⟨hi.le, hi.mem, hi.notMem⟩
  p_sup i x hi := h.p_sup i x ⟨hi.le, hi.mem, hi.notMem⟩

variable {Q : PairSetting hG (S')} {ρ : StepRadii} {𝓡 : Set (Root (S') N)} {i : ℕ} {Y W : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 S))}

/-- **What the sets of a term and the numbers have to satisfy** for the pairs of the scale `j` on the domain `X` with the sequence `Ω`: the layers of the sequence are those
of the step; the part of the support of the term in the support of the label lies in `X`; the bounds of the forms are asked on a set `Ys` in `X`, and those of the gauge field, with the
constants `τ_l`, on the set `Yt`, on which the gauge field of the pairs is regular (`IsRegularIn`). -/
structure IsReadBy (S : SeqDom) (ρ : StepRadii) (τ : ℕ → ℝ) (j : ℕ) (Ω : ℕ → Set (Tor (ellT S.L S.mT))) (X : Set (Tor (ellT S.L S.mT)))
    (Y W : Finset (Site (SequenceAverages.N0 S))) (Yt Ys : Set (Tor (ellT S.L S.mT))) (t ν₁ γ₀ : ℝ) : Prop where
  le : j ≤ S.k
  layer : ∀ x ∈ RetainedSmallField.fineSet S (X ∪ Yt), InLayer S Ω j (S.toDomSeq.sc x) x
  sites : ∀ x ∈ Y ∩ W, S.ef x ∈ X
  subset : SitesIn S Ys X
  regular : ∀ l ≤ j, τ l ≤ t
  radius₁ : ∀ l ≤ j, ρ.ρ₁ l ≤ ν₁
  second : ∀ l ≤ j, ρ.ρ₀ l / ρ.CJ ≤ γ₀
  small : ν₁ < 1 / 1024

/-- **A formed pair whose gauge field is regular on the margin has a representative with the bounds of a step's argument**, and so has every transform by `G` of its arguments, also in the normal form. On the bonds of the
domain of the pair the gauge field and the form of the representative are the transforms of those of the pair. -/
theorem exists_represents_of_formed (hc : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N S.L) {τ : ℕ → ℝ} {s : PairSize}
    {P : PairData (S') N} {F : BaseForms N (S')} (hP : (P, F) ∈ formedSet Q ρ 𝓡 s) {Yt Ys : Set (Tor (ellT S.L S.mT))} {t₀ ν₁ γ₀ : ℝ}
    (hR : IsReadBy S ρ τ P.j P.Ω P.X Y W Yt Ys t₀ ν₁ γ₀) (hreg : IsRegularIn hG S τ P.j P.Ω Yt P.U) {t : BdArgs N (SequenceAverages.N0 S) i Y} (ht : t.1 = pairRestrict Y (P.Ub, P.J))
    {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) :
    ∃ x : RepArgs N (SequenceAverages.N0 S) i, x.Represents G (aC S) W ((t.gauge u).normal W Rb) ∧ IsStepArg hG S Yt Ys Q.βd t₀ (2 * ν₁) γ₀ x.U x.A x.K x.ψ x.p ∧
      ∀ μ y, y ∈ bondsOf (RetainedSmallField.fineSet S P.X) μ → x.U μ y = P.U.gauge u μ y ∧ x.A μ y = Ad (u y) (F.A μ y) := by
  obtain ⟨⟨r, tw, R, hF, -⟩, hE'⟩ := hP
  have hE := ExplicitConditions.of_setDomains hE'
  have hd : ∀ l ≤ P.j, ρ.factor s P.j l ≤ 1 := fun l hl => (hρ.factor_mem s hl).2
  have hCJ : 0 ≤ ρ.CJ := by linarith only [hρ.one_le_CJ]
  have hν : ∀ l ≤ P.j, ρ.factor s P.j l * ρ.ρ₁ l ≤ ν₁ := fun l hl => (mul_le_of_le_one_left (hρ.ρ₁_nonneg l) (hd l hl)).trans (hR.radius₁ l hl)
  have ha := SequenceAverages.a0_pos S
  have hsm : ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S P.X) μ → ‖aC S • F.A μ x‖ < 1 / 1024 := fun μ x hx => by
    have hl := hR.layer x (Or.inl hx.1)
    have h3 := S.sp_mono (Nat.zero_le (S.toDomSeq.sc x))
    have h4 : sp S.L S.k 0 = SequenceAverages.a0 S := by unfold SequenceAverages.a0 sp; rw [pow_zero, one_mul]
    rw [h4] at h3
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact ((mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans ((hE.form_sup _ x hl μ hx).trans (hν _ hl.le))).trans_lt hR.small
  have h1 := ExplicitConditions.represents_edge (S := S) (i := i) hR.le hE hG (V := P.U) (fun _ _ _ => rfl) hE.real_mem hR.sites hsm (t := t) (fun b _ => by rw [ht]; rfl) fun b _ _ => by rw [ht]; rfl
  have h2 := IsStepArg.of_explicit (hG := hG) (Yt := Yt) (Ys := Ys) (t := t₀) (ν₁ := ν₁) (γ₀ := γ₀) (ExplicitConditions.edge (S := S) hR.le hE (V := P.U) (fun _ _ _ => rfl) hE.real_mem)
    (fun μ x hx => ite_eq_right hx) hR.layer hreg hR.regular hν ((div_nonneg (hρ.ρ₀_nonneg 0) hCJ).trans (hR.second 0 (Nat.zero_le _)))
    (fun l hl => (mul_le_of_le_one_left (div_nonneg (hρ.ρ₀_nonneg l) hCJ) (hd l hl)).trans (hR.second l hl)) hR.subset ((hρ.ρ₁_nonneg 0).trans (hR.radius₁ 0 (Nat.zero_le _)))
  refine ⟨_, (h1.gaugeBy hG hc hu).congr (Rb := Rb) (BdArgs.agree_normal _).symm, h2.gauge hu, fun μ y hy => ⟨?_, ?_⟩⟩
  · rfl
  · exact congrArg (Ad (u y)) (edgeA_of_mem (S := S) (Z := P.X) (A' := F.A) hy)

end CoreLean.WilsonLoop

end
