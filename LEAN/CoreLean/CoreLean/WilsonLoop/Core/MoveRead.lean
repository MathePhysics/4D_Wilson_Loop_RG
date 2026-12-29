module

public import CoreLean.WilsonLoop.Core.JoinedGood
public import CoreLean.WilsonLoop.Core.ArgLayer

@[expose] public section

/-!
# The old `𝐑`-terms at the arguments of a step

Core, `cor:layer-r-potentials` for the boundary terms of a step. A step evaluates an old `𝐑`-term along the moves over the pair of its argument. The argument has to be such
that the moved pairs lie in the domain of the term.

* `moveRead`: the arguments over whose pair all moved pairs with bounded numbers lie in a set `𝔇`.
* `RepArgs.eventually_mem_moveRead`: this passes to the arguments near a representative.
* `isGoodAt_moveRead`: it holds near the representatives of a joined pair.
* `formFam_of_moveRead`, `RepArgs.analyticAt_pairFn`: the term is a holomorphic function of the form, and of the argument and the form.
* `IsOldTerm.pairFn_gauge`: over a real pair the term is invariant along the complex moves.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {i n j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (hG) in
/-- **The arguments over whose pair the moved pairs lie in `𝔇`**, for all fields with values in `𝔤^c` whose numbers on `X` at the scale `n` are at most `t`. -/
def moveRead (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) (β t : ℝ) (𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) :
    Set (RepArgs N (SequenceAverages.N0 S) i) :=
  {x | ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → FieldBounds S X n x.U β t H → pairMove hG (x.config (aC S), x.current (aC S)) H ∈ 𝔇}

variable {X : Set (Tor (ellT S.L S.mT))} {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ β t : ℝ}

/-- The pair of a representative has values in `G^c` and `𝔤^c`. -/
theorem RepArgs.isComplexPair (hG : G.LieInput) (hle : G.carrier ≤ G.complexified) {x : RepArgs N (SequenceAverages.N0 S) i} (hb : x.IsBase G) (hl : x.LieForms G) :
    IsComplexPair G (x.config (aC S), x.current (aC S)) := fun μ y =>
  ⟨RepArgs.config_mem (T := S) hG hle hb hl μ y, (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem
    (WalkFamilies.Ds2_mem_lieC hG _ (fun μ y => hle (hb.U_mem μ y)) hb.K_mem _ _) (D0_mem_lieC hG _ (fun μ y => hle (hb.U_mem μ y)) hb.ψ_mem _ _)) (hl.2 μ y)⟩

/-- The second entry of the arguments over a representative is holomorphic in the parameters. -/
theorem RepArgs.analyticAt_current {x₀ : RepArgs N (SequenceAverages.N0 S) i} (z₀ : RepCoords hG (SequenceAverages.N0 S) i) (μ : Fin 4) (y : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun z => (x₀.ofCoords z).current (aC S) μ y) z₀ := by
  have hp0 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) i => z.2.1) z₀ := analyticAt_fst.comp analyticAt_snd
  have hp : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) i => (z.2.1 μ y : Mat)) z₀ :=
    ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hp0 μ) y)
  exact (analyticAt_const (v := (Ds2 (aC S) x₀.U x₀.K + D0 (aC S) x₀.U x₀.ψ) μ y)).add hp

/-- **The moved pairs lie in the domain of the term at all arguments near a representative** if they do so there: the domain is open, and the fields with bounded numbers form
a compact set. -/
theorem RepArgs.eventually_mem_moveRead (ho : IsOldTerm G X 𝔇 f ϱ) (hle : G.carrier ≤ G.complexified) (hN : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    {x : RepArgs N (SequenceAverages.N0 S) i} (hb : x.IsBase G) (hl : x.LieForms G) (hh : ∀ l μ y, x.h l μ y ∈ G.lieC) (h0 : x ∈ moveRead hG X n β t 𝔇) :
    ∀ᶠ z in 𝓝 (x.coords hG), x.ofCoords z ∈ moveRead hG X n β t 𝔇 := by
  have e0 : x.ofCoords (x.coords hG) = x := RepArgs.ofCoords_coords hl.1 hl.2 hh
  refine ho.eventually_moves (V := x.U) hN (q := fun z => ((x.ofCoords z).config (aC S), (x.ofCoords z).current (aC S)))
    (fun μ y => RepArgs.analyticAt_config (T := S) _ μ y) (fun μ y => RepArgs.analyticAt_current _ μ y)
    (Eventually.of_forall fun z => RepArgs.isComplexPair hG hle (RepArgs.IsBase.ofCoords (T := S) hb z) (RepArgs.lieForms_ofCoords (T := S) z)) ?_
  rw [e0]
  exact h0

/-! ### The term as a function of the form and of the argument -/

/-- **An old term at an argument is a function of the forms.** -/
theorem formFam_of_moveRead (ho : IsOldTerm G X 𝔇 f ϱ) (hle : G.carrier ≤ G.complexified) {x : RepArgs N (SequenceAverages.N0 S) i} (hb : x.IsBase G) (hl : x.LieForms G)
    (hm : x ∈ moveRead hG X n β t 𝔇) : FormFam hG S X n β x.U t (pairFn hG (x.config (aC S), x.current (aC S)) f) ϱ where
  holo H hH h hh hF := ho.analyticAt_pairMove (E := Form1 N (SequenceAverages.N0 S)) (q := fun _ => (x.config (aC S), x.current (aC S))) (H := fun H => projF hG S H)
    (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_const) (fun μ y => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((projF hG S).analyticAt _) μ) y)
    (Eventually.of_forall fun _ => RepArgs.isComplexPair hG hle hb hl) (fun H ν y => (JacZ.projC hG (H ν y)).2) (by
      rw [projF_of_mem hH]
      exact hm H hH (hF.mono_h hh.le))
  bound H hH h hh hF := by
    show ‖f (pairMove hG _ (projF hG S H))‖ ≤ ϱ
    rw [projF_of_mem hH]
    exact ho.bound _ (hm H hH (hF.mono_h hh.le))

/-- The parameters of the arguments and the forms form a space of finite dimension. -/
theorem RepArgs.finiteDimensional_coords (hG : G.LieInput) (S : SeqDom) (i : ℕ) :
    FiniteDimensional ℂ (RepCoords hG (SequenceAverages.N0 S) i × Form1 N (SequenceAverages.N0 S)) := by
  have h1 : FiniteDimensional ℂ (RepCoords hG (SequenceAverages.N0 S) i) := inferInstance
  have h2 : FiniteDimensional ℂ (Form1 N (SequenceAverages.N0 S)) := inferInstance
  exact inferInstance

/-- **An old term is holomorphic in the argument and in the form.** -/
theorem RepArgs.analyticAt_pairFn (ho : IsOldTerm G X 𝔇 f ϱ) (hle : G.carrier ≤ G.complexified) {x₀ : RepArgs N (SequenceAverages.N0 S) i} (hb : x₀.IsBase G)
    {z₀ : RepCoords hG (SequenceAverages.N0 S) i} (hm : x₀.ofCoords z₀ ∈ moveRead hG X n β t 𝔇) {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ ν y, H ν y ∈ G.lieC)
    (hF : FieldBounds S X n x₀.U β t H) : AnalyticAt ℂ (fun q : RepCoords hG (SequenceAverages.N0 S) i × Form1 N (SequenceAverages.N0 S) =>
      pairFn hG ((x₀.ofCoords q.1).config (aC S), (x₀.ofCoords q.1).current (aC S)) f q.2) (z₀, H) := by
  have hfd := RepArgs.finiteDimensional_coords hG S i
  refine ho.analyticAt_pairMove (E := RepCoords hG (SequenceAverages.N0 S) i × Form1 N (SequenceAverages.N0 S))
    (q := fun q => ((x₀.ofCoords q.1).config (aC S), (x₀.ofCoords q.1).current (aC S))) (H := fun q => projF hG S q.2) (fun μ y => ?_) (fun μ y => ?_)
    (fun μ y => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (((projF hG S).analyticAt _).comp analyticAt_snd) μ) y)
    (Eventually.of_forall fun q => RepArgs.isComplexPair hG hle (RepArgs.IsBase.ofCoords (T := S) hb q.1) (RepArgs.lieForms_ofCoords (T := S) q.1))
    (fun q ν y => (JacZ.projC hG (q.2 ν y)).2) ?_
  · exact AnalyticAt.comp (f := fun q : RepCoords hG (SequenceAverages.N0 S) i × Form1 N (SequenceAverages.N0 S) => q.1) (x := (z₀, H))
      (RepArgs.analyticAt_config (T := S) z₀ μ y) analyticAt_fst
  · exact AnalyticAt.comp (f := fun q : RepCoords hG (SequenceAverages.N0 S) i × Form1 N (SequenceAverages.N0 S) => q.1) (x := (z₀, H))
      (RepArgs.analyticAt_current z₀ μ y) analyticAt_fst
  · show pairMove hG _ (projF hG S H) ∈ 𝔇
    rw [projF_of_mem hH]
    exact hm H hH hF

/-! ### The invariance over real pairs -/

/-- **An old term is invariant along the complex moves over a real pair**: `f(Q'(Ad_u𝐇)) = f(Q(𝐇))` if `q'` is on `X` the transform by `u` of the pair `q`, which is real
there. Both sides are holomorphic in the form and agree at the real ones. The numbers of `𝐇` are formed with `V`, those of `Ad_u𝐇` with `V₂`. -/
theorem IsOldTerm.pairFn_gauge (ho : IsOldTerm G X 𝔇 f ϱ) (hinv : RealInvariant G X 𝔇 f) {V V₂ : Config N (SequenceAverages.N0 S)} (hV : ∀ μ y, V μ y ∈ G.carrier)
    (hV₂ : ∀ μ y, V₂ μ y ∈ G.carrier) {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ y, u y ∈ G.carrier)
    {q q' : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} (hq : FormFam hG S X n β V t (pairFn hG q f) ϱ)
    (hq' : FormFam hG S X n β V₂ t (pairFn hG q' f) ϱ)
    (hm : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → FieldBounds S X n V β t H → pairMove hG q H ∈ 𝔇)
    (hm' : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → FieldBounds S X n V₂ β t H → pairMove hG q' H ∈ 𝔇)
    (hr : ∀ μ, ∀ y ∈ bondsOf (fineSet S X) μ, q.1 μ y ∈ G.carrier) (hrJ : ∀ μ y, IsInteriorBond S (fineSet S X) μ y → q.2 μ y ∈ G.lie)
    (hcfg : ∀ μ, ∀ y ∈ bondsOf (fineSet S X) μ, q'.1 μ y = q.1.gauge u μ y) (hsec : ∀ μ y, IsInteriorBond S (fineSet S X) μ y → q'.2 μ y = Ad (u y) (q.2 μ y))
    {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ ν y, H ν y ∈ G.lieC) {h : ℝ} (hh : h < t) (hb : FieldBounds S X n V β h H) (hb₂ : FieldBounds S X n V₂ β h (AdF1 u H)) :
    pairFn hG q' f (AdF1 u H) = pairFn hG q f H := by
  have hAd : ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ ν y, H ν y ∈ G.lieC) → ∀ ν y, AdF1 u H ν y ∈ G.lieC := fun hH ν y =>
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (GaugeGroup.carrier_le_lieCStabilizer (hu y)) (hH ν y)
  have han : ∀ H : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) => AdF1 u H) H := fun H =>
    analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun y =>
      SFBounds.Ad_analyticAt analyticAt_const (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := H)) ν) y)
  -- the gauge field of the second pair, carried back
  obtain ⟨v, hv⟩ : ∃ v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, v = fun y => (u y)⁻¹ := ⟨_, rfl⟩
  have hvG : ∀ y, v y ∈ G.carrier := fun y => by rw [hv]; exact G.carrier.inv_mem (hu y)
  have huv : (V₂.gauge v).gauge u = V₂ := by
    rw [gauge_gauge, hv]
    funext μ y
    simp [Config.gauge]
  have hvu : ∀ H : Form1 N (SequenceAverages.N0 S), AdF1 v (AdF1 u H) = H := fun H => by
    funext ν y
    show Ad (v y) (Ad (u y) (H ν y)) = H ν y
    rw [← Ad_mul, hv]
    show Ad ((u y)⁻¹ * u y) (H ν y) = H ν y
    rw [inv_mul_cancel, Ad_one]
  have hto : ∀ {H : Form1 N (SequenceAverages.N0 S)} {h : ℝ}, FieldBounds S X n (V₂.gauge v) β h H → FieldBounds S X n V₂ β h (AdF1 u H) :=
    fun hb => by have h1 := hb.gauge_of_unitary (fun x => G.unitary _ (hu x)); rwa [huv] at h1
  have hbv : FieldBounds S X n (V₂.gauge v) β h H := by have h1 := hb₂.gauge_of_unitary (fun x =>
                                                          G.unitary _ (hvG x)); rwa [hvu] at h1
  -- a real pair which agrees with `q` on `X`
  obtain ⟨p, hp⟩ : ∃ p : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S), p = (fun μ y => if y ∈ bondsOf (fineSet S X) μ then q.1 μ y else 1,
    fun μ y => if IsInteriorBond S (fineSet S X) μ y then q.2 μ y else 0) := ⟨_, rfl⟩
  have hp1 : ∀ μ, ∀ y ∈ bondsOf (fineSet S X) μ, q.1 μ y = p.1 μ y := fun μ y hy => by rw [hp]; exact (ite_eq_left hy).symm
  have hp2 : ∀ μ y, IsInteriorBond S (fineSet S X) μ y → q.2 μ y = p.2 μ y := fun μ y hy => by rw [hp]; exact (ite_eq_left hy).symm
  have hpr : IsRealPair G p := by
    rw [hp]
    refine ⟨fun μ y => ?_, fun μ y => ?_⟩
    · show (if y ∈ bondsOf (fineSet S X) μ then q.1 μ y else 1) ∈ G.carrier
      split_ifs with h1
      · exact hr μ y h1
      · exact G.carrier.one_mem
    · show (if IsInteriorBond S (fineSet S X) μ y then q.2 μ y else 0) ∈ G.lie
      split_ifs with h1
      · exact hrJ μ y h1
      · exact G.zero_mem_lie
  refine eq_of_real_guarded (X := X) (Xs := X) (β := β) (ts := t) (E := 1) hV (V₂ := V₂.gauge v)
    (fun μ y => G.carrier.mul_mem (G.carrier.mul_mem (hvG _) (hV₂ μ y)) (G.carrier.inv_mem (hvG _))) one_pos
    (Φ₁ := fun H => pairFn hG q' f (AdF1 u H)) (Φ₂ := pairFn hG q f)
    (fun H hH h hh _ hb => AnalyticAt.comp (g := pairFn hG q' f) (hq'.holo _ (hAd hH) h hh (hto (by rwa [mul_one] at hb))) (han H))
    (fun H hH h hh hb _ => hq.holo H hH h hh hb) (fun H hH h hh hb hbw => ?_) hG hH hh hb (by rw [mul_one]; exact hbv)
  have hHc : ∀ ν y, H ν y ∈ G.lieC := fun ν y => GaugeGroup.lie_subset_lieC (hH ν y)
  have d1 := hm H hHc (hb.mono_h hh.le)
  have d2 := hm' _ (hAd hHc) ((hto (by rwa [mul_one] at hbw)).mono_h hh.le)
  show f (pairMove hG q' (projF hG S (AdF1 u H))) = f (pairMove hG q (projF hG S H))
  rw [projF_of_mem hHc, projF_of_mem (hAd hHc)]
  obtain ⟨g1, g2⟩ := pairMove_gauge (hG := hG) (X := X) hu (q := p) (q' := q')
    (fun μ y hy => (hcfg μ y hy).trans (by show u y * q.1 μ y * _ = u y * p.1 μ y * _; rw [hp1 μ y hy]))
    (fun μ y hy => (hsec μ y hy).trans (by rw [hp2 μ y hy])) H
  obtain ⟨k1, k2⟩ := pairMove_agree (hG := hG) (X := X) hp1 hp2 H
  have d3 := (ho.congr _ _ k1 k2).1 d1
  exact (hinv _ d3 _ d2 (isRealPair_pairMove hpr hH) u hu g1 g2).trans (ho.reads.pairMove hp1 hp2 fun _ _ _ => rfl).symm

/-- **The condition on the arguments is invariant under the gauge transformations with values in `G`**: if the moved pairs over a pair `q` with the gauge field `V` lie in
`𝔇`, then so do those over every argument whose gauge field and pair are on `X` the transforms by `u` of `V` and `q`. -/
theorem mem_moveRead_of_gauge (ho : IsOldTerm G X 𝔇 f ϱ) (h𝔇 : ∀ q ∈ 𝔇, ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y, u y ∈ G.carrier) →
      ((q.1.gauge u, AdF1 u q.2) : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) ∈ 𝔇)
    (hle : G.carrier ≤ G.complexified) (hnk : n ≤ S.k) (hN : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S) {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ y, u y ∈ G.carrier) {q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} {V : Config N (SequenceAverages.N0 S)}
    {x : RepArgs N (SequenceAverages.N0 S) i} (hU : ∀ μ, ∀ y ∈ bondsOf (fineSet S X) μ, x.U μ y = V.gauge u μ y)
    (hcfg : ∀ μ, ∀ y ∈ bondsOf (fineSet S X) μ, x.config (aC S) μ y = q.1.gauge u μ y)
    (hsec : ∀ μ y, IsInteriorBond S (fineSet S X) μ y → x.current (aC S) μ y = Ad (u y) (q.2 μ y))
    (hm : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → FieldBounds S X n V β t H → pairMove hG q H ∈ 𝔇) : x ∈ moveRead hG X n β t 𝔇 := by
  intro H hH hb
  have hu' : ∀ y, (u y)⁻¹ ∈ G.carrier := fun y => G.carrier.inv_mem (hu y)
  have eH : AdF1 u (AdF1 (fun y => (u y)⁻¹) H) = H := by
    funext μ y
    show Ad (u y) (Ad (u y)⁻¹ (H μ y)) = H μ y
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  have k1 : FieldBounds S X n V β t (AdF1 (fun y => (u y)⁻¹) H) := by
    refine FieldBounds.gauge hnk hN hu' (fun μ y hy => ?_) hb
    show V μ y = (u y)⁻¹ * x.U μ y * ((u (y + unit (SequenceAverages.N0 S) μ))⁻¹)⁻¹
    rw [hU μ y hy]
    show V μ y = (u y)⁻¹ * (u y * V μ y * (u (y + unit (SequenceAverages.N0 S) μ))⁻¹) * ((u (y + unit (SequenceAverages.N0 S) μ))⁻¹)⁻¹
    group
  have k2 := h𝔇 _ (hm _ (fun ν y => GaugeGroup.Ad_mem_lieC hG (hle (hu' y)) (hH ν y)) k1) u hu
  obtain ⟨g1, g2⟩ := pairMove_gauge (hG := hG) (X := X) hu (q := q) (q' := (x.config (aC S), x.current (aC S))) hcfg hsec (AdF1 (fun y => (u y)⁻¹) H)
  rw [eH] at g1 g2
  exact (ho.congr _ _ g1 g2).2 k2

/-! ### The joined pairs -/

section Good

variable {R' : ℕ} {hR' : 1 ≤ R'} {Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {h0 : Ω' 0 = univ} {h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j} {h2 : ∀ j, S.k < j → Ω' j = ∅}
  {h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c}
  {h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))}

set_option hygiene false in
local notation "S'" => setDomains S R' hR' Ω' h0 h1 h2 h3 h4

variable {Q : PairSetting hG (S')} {ρ : StepRadii} {𝓡 : Set (Root (S') N)} {Y W : Finset (Site (SequenceAverages.N0 S))} {Yt Ys : Set (Tor (ellT S.L S.mT))} {t₀ ν₁ γ₀ : ℝ}
  {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S))} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))} {ad : Set (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
  {P : PairData (S') N} {F : BaseForms N (S')} {Rb : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 S))} {rb : BoundaryRadii} {Ω : ℕ → Set (Tor (ellT S.L S.mT))}

/-- **An old `𝐑`-term is defined at the moved pairs near the representatives of a joined pair** `P`, if its domain contains the joined pairs of its scale on `X`
(`hcont`) and is invariant under the gauge transformations with values in `G` (`h𝔇`). The pair is joined over the sequence of a later step. -/
theorem isGoodAt_moveRead (ho : IsOldTerm G X 𝔇 f ϱ) (h𝔇 : ∀ q ∈ 𝔇, ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y, u y ∈ G.carrier) →
      ((q.1.gauge u, AdF1 u q.2) : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) ∈ 𝔇)
    (hnk : n ≤ S.k) (hN : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S) {ts : ℝ} (hP : StepPairRead Q ρ 𝓡 P n j Ω X ts)
    (hcont : ∀ (P₁ : PairData (S') N) (F₁ : BaseForms N (S')), JoinedToReal G (formedSet Q ρ 𝓡 .strict) (P₁, F₁) → P₁.j = j → P₁.Ω = Ω → P₁.X = X → (P₁.Ub, P₁.J) ∈ 𝔇)
    (hXW : ∀ y ∈ fineSet S X, y ∈ Y ∩ W) (ht : t < ts) :
    IsGoodAt Q (moveRead hG X n Q.βd t 𝔇) Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F := by
  intro r h _ _ _ u hu _ x hx _ hxr hxh hxU
  have hle := hP.complexified
  have hXP : ∀ {μ y}, y ∈ bondsOf (fineSet S X) μ → y ∈ bondsOf (fineSet S P.X) μ := fun hy => ⟨hP.domain hy.1, hP.domain hy.2⟩
  have hYW : ∀ {μ y}, y ∈ bondsOf (fineSet S X) μ → ((μ, y) : Fin 4 × Site (SequenceAverages.N0 S)) ∈ bondsIn (Y ∩ W) := fun hy => mem_bondsIn.2 ⟨hXW _ hy.1, hXW _ hy.2⟩
  refine RepArgs.eventually_mem_moveRead ho hle hN (hx.isBase hxr) ⟨hx.A_mem, hx.p_mem⟩ hxh (mem_moveRead_of_gauge (q := (P.Ub, P.J)) (V := P.U) ho h𝔇 hle hnk hN hu
    (fun μ y hy => (hxU μ y (hXP hy)).1) (fun μ y hy => ?_) (fun μ y hy => ?_) fun H hH hb => ?_)
  · exact (hx.eq_U ⟨(μ, y), bondsIn_mono Finset.inter_subset_left (hYW hy)⟩ (hYW hy)).symm.trans (ite_eq_left (hYW hy))
  · have e1 : ((μ, y) : Fin 4 × Site (SequenceAverages.N0 S)) ∈ innerBondsIn (Y ∩ W) :=
      RepArgs.mem_innerBondsIn_of_isInteriorBond (WalkFamilies.isInteriorBond_mono (fun z hz => Finset.mem_coe.2 (hXW z hz)) hy)
    exact (hx.eq_J ⟨(μ, y), bondsIn_mono Finset.inter_subset_left (hYW hy.1)⟩ (hYW hy.1) e1).symm.trans (ite_eq_left ⟨hYW hy.1, e1⟩)
  · have f1' := fieldBounds_setDomains (hR' := hR') (h0 := h0) (h1 := h1) (h2 := h2) (h3 := h3) (h4 := h4) hb
    obtain ⟨F₁, hJ⟩ := hP.joined hH ht f1'
    exact hcont _ F₁ hJ rfl rfl rfl

end Good

end CoreLean.WilsonLoop

end
