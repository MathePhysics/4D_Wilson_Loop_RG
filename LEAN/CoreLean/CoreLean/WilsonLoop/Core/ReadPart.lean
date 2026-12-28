module

public import CoreLean.WilsonLoop.Core.PairConj
public import CoreLean.WilsonLoop.Core.EffectiveTerms
public import CoreLean.WilsonLoop.Core.OpenClasses

@[expose] public section

/-!
# The parts of a boundary term

Core, `eq:new-boundary-term`: a new boundary term is a sum of parts, each a function of a pair on the support `Y = X^♮`, of the fluctuation fields `F`, of a
rotation `r`, and of a boundary field `h`. A part is defined where its construction reads its arguments, on a set `Dat F p`, and reads the pair at the bonds of
`Y ∩ W`, its second entry at the interior bonds, the rotation at the sites of `Y`, and the boundary field at given bonds.

* `BdArgs.gauge`, `BdArgs.conj`; `BdArgs.Agree`: agreement where a term reads its arguments; `BdArgs.normal`: the
  arguments which are trivial elsewhere.
* `IsReadPart`: the properties of a part. They are kept by restriction (`IsReadPart.mono`), sums (`IsReadPart.sum`), the sign (`IsReadPart.neg`), and the real part
  (`IsReadPart.realPart`); `isReadPart_rTerm`: the term of a family of `𝐑`-terms.
-/

open Finset

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open ConjAlgebra

variable {N n j : ℕ} [NeZero n] {G : GaugeGroup N} {Y W : Finset (Site n)} {P : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace BdArgs

/-- The simultaneous gauge transformation of the pair, of the rotation, and of the boundary field. -/
def gauge (u : Site n → GLN) (t : BdArgs N n j Y) : BdArgs N n j Y := (t.1.gauge u, u * t.2.1, adForms u t.2.2)

/-- The conjugate arguments. -/
def conj (t : BdArgs N n j Y) : BdArgs N n j Y := (t.1.conj, fun x => conjU (t.2.1 x), fun i μ x => (t.2.2 i μ x)ᴴ)

variable (G) in
/-- The arguments with values in `G` and `𝔤`. -/
def Real (t : BdArgs N n j Y) : Prop := t.1.IsReal G ∧ (∀ x, t.2.1 x ∈ G.carrier) ∧ ∀ i μ x, t.2.2 i μ x ∈ G.lie

/-- **Two arguments agree where a term reads them**: the pairs at the bonds of `Y ∩ W`, their second entries at its interior bonds, the rotations at the sites
of `Y`, and the boundary fields at the bonds of the sets `Rb i`. -/
structure Agree (W : Finset (Site n)) (Rb : Fin j → Set (Fin 4 × Site n)) (t t' : BdArgs N n j Y) : Prop where
  U : ∀ b : bondsIn Y, b.1 ∈ bondsIn (Y ∩ W) → t.1.U b = t'.1.U b
  J : ∀ b : bondsIn Y, b.1 ∈ bondsIn (Y ∩ W) → b.1 ∈ innerBondsIn (Y ∩ W) → t.1.J b = t'.1.J b
  r : ∀ x ∈ Y, t.2.1 x = t'.2.1 x
  h : ∀ i μ x, (μ, x) ∈ Rb i → t.2.2 i μ x = t'.2.2 i μ x

variable {Rb : Fin j → Set (Fin 4 × Site n)} {t t' t'' : BdArgs N n j Y}

theorem Agree.refl (t : BdArgs N n j Y) : Agree W Rb t t := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem Agree.symm (h : Agree W Rb t t') : Agree W Rb t' t :=
  ⟨fun b hb => (h.U b hb).symm, fun b hb hi => (h.J b hb hi).symm, fun x hx => (h.r x hx).symm, fun i μ x hx => (h.h i μ x hx).symm⟩

theorem Agree.trans (h : Agree W Rb t t') (h' : Agree W Rb t' t'') : Agree W Rb t t'' :=
  ⟨fun b hb => (h.U b hb).trans (h'.U b hb), fun b hb hi => (h.J b hb hi).trans (h'.J b hb hi), fun x hx => (h.r x hx).trans (h'.r x hx),
    fun i μ x hx => (h.h i μ x hx).trans (h'.h i μ x hx)⟩

theorem Agree.gauge (h : Agree W Rb t t') (u : Site n → GLN) : Agree W Rb (t.gauge u) (t'.gauge u) where
  U b hb := by
    show u _ * t.1.U b * _ = u _ * t'.1.U b * _
    rw [h.U b hb]
  J b hb hi := congrArg (Ad (u b.1.2)) (h.J b hb hi)
  r x hx := congrArg (u x * ·) (h.r x hx)
  h i μ x hx := congrArg (Ad (u x)) (h.h i μ x hx)

theorem Agree.conj (h : Agree W Rb t t') : Agree W Rb t.conj t'.conj where
  U b hb := congrArg conjU (h.U b hb)
  J b hb hi := congrArg Matrix.conjTranspose (h.J b hb hi)
  r x hx := congrArg conjU (h.r x hx)
  h i μ x hx := congrArg Matrix.conjTranspose (h.h i μ x hx)

theorem conj_gauge {u : Site n → GLN} (hu : ∀ x, u x ∈ G.carrier) (t : BdArgs N n j Y) : (t.gauge u).conj = t.conj.gauge u := by
  have hc : ∀ x, conjU (u x) = u x := fun x => conjU_of_unitary (G.unitary _ (hu x))
  refine Prod.ext (PairOn.conj_gauge hu t.1) (Prod.ext (funext fun x => ?_) (funext fun i => funext fun μ => funext fun x => ?_))
  · show conjU (u x * t.2.1 x) = u x * conjU (t.2.1 x)
    rw [conjU_mul, hc]
  · show (Ad (u x) (t.2.2 i μ x))ᴴ = Ad (u x) (t.2.2 i μ x)ᴴ
    rw [← Ad_conjU, hc]

theorem Real.conj_eq (h : t.Real G) : t.conj = t :=
  Prod.ext h.1.conj_eq (Prod.ext (funext fun x => conjU_of_unitary (G.unitary _ (h.2.1 x)))
    (funext fun i => funext fun μ => funext fun x => (GaugeGroup.mem_lie_iff.1 (h.2.2 i μ x)).2))

theorem Complexified.conj (h : t.Complexified G) : t.conj.Complexified G :=
  ⟨h.1.conj, fun x => conjU_mem_complexified (h.2.1 x), fun i μ x => G.conjTranspose_mem_lieC (h.2.2 i μ x)⟩

theorem gauge_one (t : BdArgs N n j Y) : t.gauge 1 = t := by
  refine Prod.ext (PairOn.gauge_one _) (Prod.ext (one_mul _) (funext fun i => funext fun μ => funext fun x => ?_))
  show ((1 : GLN) : Mat) * t.2.2 i μ x * ((1⁻¹ : GLN) : Mat) = t.2.2 i μ x
  rw [_root_.inv_one, Units.val_one, one_mul, mul_one]

theorem gauge_gauge (u v : Site n → GLN) (t : BdArgs N n j Y) : (t.gauge u).gauge v = t.gauge (v * u) := by
  refine Prod.ext (PairOn.gauge_gauge _ _ _) (Prod.ext (mul_assoc _ _ _).symm (funext fun i => funext fun μ => funext fun x => ?_))
  show Ad (v x) (Ad (u x) (t.2.2 i μ x)) = Ad (v x * u x) (t.2.2 i μ x)
  rw [Ad_mul]

open Classical in
/-- **The arguments which are trivial where a term does not read them.** -/
def normal (W : Finset (Site n)) (Rb : Fin j → Set (Fin 4 × Site n)) (t : BdArgs N n j Y) : BdArgs N n j Y :=
  (⟨fun b => if b.1 ∈ bondsIn (Y ∩ W) then t.1.U b else 1, fun b => if b.1 ∈ bondsIn (Y ∩ W) ∧ b.1 ∈ innerBondsIn (Y ∩ W) then t.1.J b else 0⟩,
    fun x => if x ∈ Y then t.2.1 x else 1, fun i μ x => if (μ, x) ∈ Rb i then t.2.2 i μ x else 0)

theorem agree_normal (t : BdArgs N n j Y) : Agree W Rb (t.normal W Rb) t :=
  ⟨fun _ hb => ite_eq_left hb, fun _ hb hi => ite_eq_left ⟨hb, hi⟩, fun _ hx => ite_eq_left hx, fun _ _ _ hx => ite_eq_left hx⟩

open Classical in
theorem Agree.normal_eq (h : Agree W Rb t t') : t.normal W Rb = t'.normal W Rb := by
  refine Prod.ext (PairOn.ext (funext fun b => ?_) (funext fun b => ?_)) (Prod.ext (funext fun x => ?_) (funext fun i => funext fun μ => funext fun x => ?_))
  · show (if _ then _ else _) = if _ then _ else _
    split_ifs with hb
    exacts [h.U b hb, rfl]
  · show (if _ then _ else _) = if _ then _ else _
    split_ifs with hb
    exacts [h.J b hb.1 hb.2, rfl]
  · show (if _ then _ else _) = if _ then _ else _
    split_ifs with hx
    exacts [h.r x hx, rfl]
  · show (if _ then _ else _) = if _ then _ else _
    split_ifs with hx
    exacts [h.h i μ x hx, rfl]

open Classical in
theorem Complexified.normal (h : t.1.MemComplexified G) (hr : ∀ x, t.2.1 x ∈ G.complexified) (hh : ∀ i μ x, (μ, x) ∈ Rb i → t.2.2 i μ x ∈ G.lieC) :
    (t.normal W Rb).Complexified G := by
  have h0 : (0 : Mat) ∈ G.lieC := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  refine ⟨fun b => ⟨?_, ?_⟩, fun x => ?_, fun i μ x => ?_⟩
  · show (if _ then _ else _) ∈ _
    split_ifs
    exacts [(h b).1, G.complexified.one_mem]
  · show (if _ then _ else _) ∈ _
    split_ifs
    exacts [(h b).2, h0]
  · show (if _ then _ else _) ∈ _
    split_ifs
    exacts [hr x, G.complexified.one_mem]
  · show (if _ then _ else _) ∈ _
    split_ifs with hx
    exacts [hh i μ x hx, h0]

open Classical in
theorem Real.normal (h : t.Real G) : (t.normal W Rb).Real G := by
  refine ⟨fun b => ⟨?_, ?_⟩, fun x => ?_, fun i μ x => ?_⟩
  · show (if _ then _ else _) ∈ _
    split_ifs
    exacts [(h.1 b).1, G.carrier.one_mem]
  · show (if _ then _ else _) ∈ _
    split_ifs
    exacts [(h.1 b).2, G.zero_mem_lie]
  · show (if _ then _ else _) ∈ _
    split_ifs
    exacts [h.2.1 x, G.carrier.one_mem]
  · show (if _ then _ else _) ∈ _
    split_ifs with hx
    exacts [h.2.2 i μ x, G.zero_mem_lie]

/-- The normal form of a holomorphic family is holomorphic. -/
theorem differentiableOn_normal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {O : Set V} {φ : V → BdArgs N n j Y}
    (h : DifferentiableOn ℂ (embed ∘ φ) O) : DifferentiableOn ℂ (fun v => embed ((φ v).normal W Rb)) O := by
  have hU : ∀ b, DifferentiableOn ℂ (fun v => ((φ v).1.U b : Mat)) O := differentiableOn_pi.1 h.fst.fst
  have hJ : ∀ b, DifferentiableOn ℂ (fun v => (φ v).1.J b) O := differentiableOn_pi.1 h.fst.snd
  have hr : ∀ x, DifferentiableOn ℂ (fun v => ((φ v).2.1 x : Mat)) O := differentiableOn_pi.1 h.snd.fst
  have hh : ∀ i μ x, DifferentiableOn ℂ (fun v => (φ v).2.2 i μ x) O := fun i μ x => differentiableOn_pi.1 (differentiableOn_pi.1 (differentiableOn_pi.1 h.snd.snd i) μ) x
  refine ((differentiableOn_pi.2 fun b => ?_).prodMk (differentiableOn_pi.2 fun b => ?_)).prodMk ((differentiableOn_pi.2 fun x => ?_).prodMk
    (differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun μ => differentiableOn_pi.2 fun x => ?_))
  · by_cases hb : b.1 ∈ bondsIn (Y ∩ W)
    · exact (hU b).congr fun v _ => congrArg Units.val (ite_eq_left hb)
    · exact (differentiableOn_const (1 : Mat)).congr fun v _ => congrArg Units.val (ite_eq_right hb)
  · by_cases hb : b.1 ∈ bondsIn (Y ∩ W) ∧ b.1 ∈ innerBondsIn (Y ∩ W)
    · exact (hJ b).congr fun v _ => ite_eq_left hb
    · exact (differentiableOn_const (0 : Mat)).congr fun v _ => ite_eq_right hb
  · by_cases hx : x ∈ Y
    · exact (hr x).congr fun v _ => congrArg Units.val (ite_eq_left hx)
    · exact (differentiableOn_const (1 : Mat)).congr fun v _ => congrArg Units.val (ite_eq_right hx)
  · by_cases hx : (μ, x) ∈ Rb i
    · exact (hh i μ x).congr fun v _ => ite_eq_left hx
    · exact (differentiableOn_const (0 : Mat)).congr fun v _ => ite_eq_right hx

end BdArgs

/-- The conjugate fields. -/
def conjForms (F : ScaleForms N n) : ScaleForms N n := fun i μ x => (F i μ x)ᴴ

omit [NeZero n] in
theorem conjForms_of_mem_lie {F : ScaleForms N n} (h : ∀ i μ x, F i μ x ∈ G.lie) : conjForms F = F :=
  funext fun i => funext fun μ => funext fun x => (GaugeGroup.mem_lie_iff.1 (h i μ x)).2

variable (G W) in
/-- **The properties of a part of a boundary term** on the sets `Dat F p` of its arguments, with the bound `b`:

* it is holomorphic along the families of its arguments with values in `G^c` and `𝔤^c`;
* at real arguments it is invariant under the simultaneous gauge transformations with values in `G`, and it depends on its arguments where they are read only;
* the rotations `r` and `rs` give the same value if `s` has its values in `G`, keeps the fluctuation fields, and is `1` at the sites of `A`. -/
structure IsReadPart (Rb : Fin j → Set (Fin 4 × Site n)) (A : Finset (Site n)) (Dat : ScaleForms N n → P → Set (BdArgs N n j Y))
    (val : ScaleForms N n → P → BdArgs N n j Y → ℂ) (b : ℝ) : Prop where
  holo : ∀ F p, HolomorphicAlongFamilies BdArgs.embed Set.univ (Dat F p ∩ {t | t.Complexified G}) (val F p)
  gauge : ∀ F p, (∀ i μ x, F i μ x ∈ G.lie) → ∀ t ∈ Dat F p, t.Real G → ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → ∀ t' ∈ Dat F p,
    BdArgs.Agree W Rb (t.gauge u) t' → val F p t' = val F p t
  rotated : ∀ F p q r s h, (∀ x, s x ∈ G.carrier) → (q, r, h) ∈ Dat F p → (q, r * s, h) ∈ Dat F p →
    (∀ i, 1 ≤ i → i ≤ j → ∀ μ, ∀ x ∈ Y, Ad (s x) (F i μ x) = F i μ x) → (∀ y ∈ A, s y = 1) → val F p (q, r * s, h) = val F p (q, r, h)
  norm_le : ∀ F p, ∀ t ∈ Dat F p, ‖val F p t‖ ≤ b

namespace IsReadPart

variable {Rb : Fin j → Set (Fin 4 × Site n)} {A : Finset (Site n)} {Dat Dat' : ScaleForms N n → P → Set (BdArgs N n j Y)}
  {val val' : ScaleForms N n → P → BdArgs N n j Y → ℂ} {b b' : ℝ}

/-- A part on smaller sets, with a larger bound. -/
theorem mono (h : IsReadPart G W Rb A Dat val b) (hD : ∀ F p, Dat' F p ⊆ Dat F p) (hb : b ≤ b') : IsReadPart G W Rb A Dat' val b' where
  holo F p := (h.holo F p).mono (Set.inter_subset_inter_left _ (hD F p))
  gauge F p hF t ht hr u hu t' ht' ha := h.gauge F p hF t (hD F p ht) hr u hu t' (hD F p ht') ha
  rotated F p q r s f hs ht ht' := h.rotated F p q r s f hs (hD F p ht) (hD F p ht')
  norm_le F p t ht := (h.norm_le F p t (hD F p ht)).trans hb

theorem neg (h : IsReadPart G W Rb A Dat val b) : IsReadPart G W Rb A Dat (fun F p t => -val F p t) b where
  holo F p := (h.holo F p).neg
  gauge F p hF t ht hr u hu t' ht' ha := congrArg Neg.neg (h.gauge F p hF t ht hr u hu t' ht' ha)
  rotated F p q r s f hs ht ht' h1 h2 := congrArg Neg.neg (h.rotated F p q r s f hs ht ht' h1 h2)
  norm_le F p t ht := (norm_neg _).trans_le (h.norm_le F p t ht)

/-- **A sum of parts**, where all of them are defined. -/
theorem sum {ι : Type*} (s : Finset ι) {Dat : ι → ScaleForms N n → P → Set (BdArgs N n j Y)} {val : ι → ScaleForms N n → P → BdArgs N n j Y → ℂ} {b : ι → ℝ}
    (h : ∀ i ∈ s, IsReadPart G W Rb A (Dat i) (val i) (b i)) :
    IsReadPart G W Rb A (fun F p => {t | ∀ i ∈ s, t ∈ Dat i F p}) (fun F p t => ∑ i ∈ s, val i F p t) (∑ i ∈ s, b i) where
  holo F p φ _ hφ hm := DifferentiableOn.fun_sum fun i hi => (h i hi).holo F p φ (Set.mem_univ _) hφ fun z hz => ⟨(hm hz).1 i hi, (hm hz).2⟩
  gauge F p hF t ht hr u hu t' ht' ha := sum_congr rfl fun i hi => (h i hi).gauge F p hF t (ht i hi) hr u hu t' (ht' i hi) ha
  rotated F p q r s f hs ht ht' h1 h2 := sum_congr rfl fun i hi => (h i hi).rotated F p q r s f hs (ht i hi) (ht' i hi) h1 h2
  norm_le F p t ht := (norm_sum_le _ _).trans (sum_le_sum fun i hi => (h i hi).norm_le F p t (ht i hi))

/-- The sum of two parts. -/
theorem add (h : IsReadPart G W Rb A Dat val b) (h' : IsReadPart G W Rb A Dat' val' b') :
    IsReadPart G W Rb A (fun F p => Dat F p ∩ Dat' F p) (fun F p t => val F p t + val' F p t) (b + b') where
  holo F p φ hu hφ hm := ((h.holo F p) φ hu hφ fun _ hz => ⟨(hm hz).1.1, (hm hz).2⟩).add ((h'.holo F p) φ hu hφ fun _ hz => ⟨(hm hz).1.2, (hm hz).2⟩)
  gauge F p hF t ht hr u hu t' ht' ha := congrArg₂ (· + ·) (h.gauge F p hF t ht.1 hr u hu t' ht'.1 ha) (h'.gauge F p hF t ht.2 hr u hu t' ht'.2 ha)
  rotated F p q r s f hs ht ht' h1 h2 := congrArg₂ (· + ·) (h.rotated F p q r s f hs ht.1 ht'.1 h1 h2) (h'.rotated F p q r s f hs ht.2 ht'.2 h1 h2)
  norm_le F p t ht := (norm_add_le _ _).trans (add_le_add (h.norm_le F p t ht.1) (h'.norm_le F p t ht.2))

/-! ### The real part -/

/-- The conjugate of a part. -/
theorem holo_conj {D : Set (BdArgs N n j Y)} {f : BdArgs N n j Y → ℂ} (hf : HolomorphicAlongFamilies BdArgs.embed Set.univ (D ∩ {t | t.Complexified G}) f) :
    HolomorphicAlongFamilies BdArgs.embed Set.univ ({t | t.conj ∈ D} ∩ {t | t.Complexified G}) fun t => star (f t.conj) := by
  intro φ _ hφ hm
  obtain ⟨ψ, hψ⟩ : ∃ ψ : PolydiscFamily (BdArgs N n j Y), ψ = ⟨φ.dim, star φ.centre, φ.radius, fun v => (φ.toFun (star v)).conj⟩ := ⟨_, rfl⟩
  subst hψ
  have hdom : ∀ {c v : Fin φ.dim → ℂ}, v ∈ polydisc c φ.radius → star v ∈ polydisc (star c) φ.radius := fun {c v} hv =>
    mem_polydisc.2 fun i => by
      have h := mem_polydisc.1 hv i
      rw [Metric.mem_ball, dist_eq_norm] at h ⊢
      rwa [Pi.star_apply, Pi.star_apply, ← star_sub, norm_star]
  have hdom' : ∀ {v : Fin φ.dim → ℂ}, v ∈ polydisc (star φ.centre) φ.radius → star v ∈ φ.domain := fun {v} hv => by
    have h := hdom hv
    rwa [star_star] at h
  have hU : ∀ v ∈ polydisc (star φ.centre) φ.radius, ∀ {f' : (Fin φ.dim → ℂ) → Mat}, DifferentiableOn ℂ f' φ.domain →
      DifferentiableAt ℂ (fun v => star (f' (star v))) v := fun v hv {f'} hf' => by
    have h := ((hf' _ (hdom' hv)).differentiableAt (φ.isOpen_domain.mem_nhds (hdom' hv))).star_star
    rwa [star_star] at h
  have hI : ∀ v ∈ polydisc (star φ.centre) φ.radius, ∀ {g : (Fin φ.dim → ℂ) → GLN}, DifferentiableOn ℂ (fun v => (g v : Mat)) φ.domain →
      DifferentiableAt ℂ (fun v => (conjU (g (star v)) : Mat)) v := fun v hv {g} hg => by
    have h3 : DifferentiableAt ℂ (fun v => Ring.inverse (star (g (star v) : Mat))) v :=
      DifferentiableAt.comp (g := Ring.inverse) (f := fun v => star (g (star v) : Mat)) v (differentiableAt_inverse (𝕜 := ℂ) (star (g (star v))).isUnit)
        (hU v hv hg)
    exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => (Ring.inverse_unit (star (g (star v)))).symm)
  have hφ' : DifferentiableOn ℂ (fun v => (φ.toFun v).embed) φ.domain := hφ
  have h1 : DifferentiableOn ℂ (BdArgs.embed ∘ fun v => (φ.toFun (star v)).conj) (polydisc (star φ.centre) φ.radius) := by
    refine ((differentiableOn_pi.2 fun b v hv => ?_).prodMk (differentiableOn_pi.2 fun b v hv => ?_)).prodMk ((differentiableOn_pi.2 fun x v hv => ?_).prodMk
      (differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun μ => differentiableOn_pi.2 fun x v hv => ?_))
    · exact (hI v hv (g := fun v => (φ.toFun v).1.U b) (differentiableOn_pi.1 hφ'.fst.fst b)).differentiableWithinAt
    · exact (hU v hv (f' := fun v => (φ.toFun v).1.J b) (differentiableOn_pi.1 hφ'.fst.snd b)).differentiableWithinAt
    · exact (hI v hv (g := fun v => (φ.toFun v).2.1 x) (differentiableOn_pi.1 hφ'.snd.fst x)).differentiableWithinAt
    · exact (hU v hv (f' := fun v => (φ.toFun v).2.2 i μ x)
        (differentiableOn_pi.1 (differentiableOn_pi.1 (differentiableOn_pi.1 hφ'.snd.snd i) μ) x)).differentiableWithinAt
  have h2 := hf ⟨φ.dim, star φ.centre, φ.radius, fun v => (φ.toFun (star v)).conj⟩ (Set.mem_univ _) h1 fun v hv =>
    ⟨(hm (hdom' hv)).1, BdArgs.Complexified.conj (hm (hdom' hv)).2⟩
  intro v hv
  have hv' : star v ∈ polydisc (star φ.centre) φ.radius := hdom hv
  have h3 := ((h2 _ hv').differentiableAt ((isOpen_polydisc _ _).mem_nhds hv')).star_star
  rw [star_star] at h3
  refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)).differentiableWithinAt
  show star (f (φ.toFun w).conj) = star (f (φ.toFun (star (star w))).conj)
  rw [star_star]

/-- **The real part of a part**, `½(val(F, t) + \overline{val(F̄, t̄)})`, where the arguments and their conjugates are read. -/
theorem realPart (h : IsReadPart G W Rb A Dat val b) :
    IsReadPart G W Rb A (fun F p => Dat F p ∩ {t | t.conj ∈ Dat (conjForms F) p}) (fun F p t => 1 / 2 * (val F p t + star (val (conjForms F) p t.conj))) b where
  holo F p φ hu hφ hm := (differentiableOn_const (1 / 2 : ℂ)).mul (((h.holo F p) φ hu hφ fun _ hz => ⟨(hm hz).1.1, (hm hz).2⟩).add
    ((holo_conj (h.holo (conjForms F) p)) φ hu hφ fun _ hz => ⟨(hm hz).1.2, (hm hz).2⟩))
  gauge F p hF t ht hr u hu t' ht' ha := by
    have e := conjForms_of_mem_lie hF
    have h1 := h.gauge F p hF t ht.1 hr u hu t' ht'.1 ha
    have h2 := ha.conj
    rw [BdArgs.conj_gauge hu, hr.conj_eq] at h2
    have h3 : t'.conj ∈ Dat F p := by have := ht'.2; rwa [Set.mem_ofPred_eq, e] at this
    have h4 := h.gauge F p hF t ht.1 hr u hu _ h3 h2
    rw [e, h1, h4, hr.conj_eq]
  rotated F p q r s f hs ht ht' h1 h2 := by
    have hc : ∀ x, conjU (s x) = s x := fun x => conjU_of_unitary (G.unitary _ (hs x))
    have e : (fun x => conjU ((r * s) x)) = (fun x => conjU (r x)) * s := funext fun x => (conjU_mul _ _).trans (congrArg (conjU (r x) * ·) (hc x))
    have e' : BdArgs.conj (q, r * s, f) = (q.conj, (fun x => conjU (r x)) * s, fun i μ x => (f i μ x)ᴴ) := Prod.ext rfl (Prod.ext e rfl)
    have h3 := h.rotated F p q r s f hs ht.1 ht'.1 h1 h2
    have h4 := h.rotated (conjForms F) p q.conj (fun x => conjU (r x)) s (fun i μ x => (f i μ x)ᴴ) hs ht.2 (e' ▸ ht'.2)
      (fun i hi hj μ x hx => by
        show Ad (s x) (F i μ x)ᴴ = (F i μ x)ᴴ
        rw [← hc x, Ad_conjU, h1 i hi hj μ x hx]) h2
    rw [e', h3, h4]
    rfl
  norm_le F p t ht := by
    have h1 := h.norm_le F p t ht.1
    have h2 := h.norm_le _ p _ ht.2
    have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_mul, h3]
    have h4 := norm_add_le (val F p t) (star (val (conjForms F) p t.conj))
    rw [norm_star] at h4
    linarith only [h1, h2, h4]

/-- The value of the real part at real arguments. -/
theorem realPart_of_real {F : ScaleForms N n} (hF : ∀ i μ x, F i μ x ∈ G.lie) (p : P) {t : BdArgs N n j Y} (ht : t.Real G) :
    1 / 2 * (val F p t + star (val (conjForms F) p t.conj)) = ((val F p t).re : ℂ) := by
  rw [conjForms_of_mem_lie hF, ht.conj_eq, ← starRingEnd_apply, Complex.add_conj]
  push_cast
  ring

/-! ### The terms of the operation -/

/-- **The term of a family of `𝐑`-terms** whose set lies in `Y ∩ W`, as a part. -/
theorem rTerm {π ρ : CubeGrid n} {R : RTermFamily N π} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))} {ϱ κ : ℝ} (hR : R.IsBounded G 𝔘 ρ ϱ κ)
    {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) (hY : R.sites X ⊆ Y) (hW : R.sites X ⊆ W) (Rb : Fin j → Set (Fin 4 × Site n)) (A : Finset (Site n)) :
    IsReadPart (P := P) G W Rb A (fun _ _ => {t : BdArgs N n j Y | t.1.restrict hY ∈ R.domain X}) (fun _ _ t => R X (t.1.restrict hY))
      (ϱ * Real.exp (-κ * π.linSize X)) where
  holo F p φ _ hφ hm := by
    refine hR.holomorphicAlong X hX ⟨φ.dim, φ.centre, φ.radius, fun z => (φ.toFun z).1.restrict hY⟩ (Set.mem_univ _) ?_ fun z hz =>
      ⟨(hm hz).1, (hm hz).2.1.restrict hY⟩
    have h1 : DifferentiableOn ℂ (fun z => (φ.toFun z).embed) φ.domain := hφ
    exact (differentiableOn_pi.2 fun b : bondsIn (R.sites X) => differentiableOn_pi.1 h1.fst.fst ⟨b.1, bondsIn_mono hY b.2⟩).prodMk
      (differentiableOn_pi.2 fun b : bondsIn (R.sites X) => differentiableOn_pi.1 h1.fst.snd ⟨b.1, bondsIn_mono hY b.2⟩)
  gauge F p _ t ht hr u hu t' _ ha := by
    have hYW : R.sites X ⊆ Y ∩ W := subset_inter hY hW
    have e : (t'.1.restrict hY).EqInner ((t.1.restrict hY).gauge u) := by
      refine ⟨funext fun b => (ha.U ⟨b.1, bondsIn_mono hY b.2⟩ (bondsIn_mono hYW b.2)).symm, fun b hb =>
        (ha.J ⟨b.1, bondsIn_mono hY b.2⟩ (bondsIn_mono hYW b.2) (mem_innerBondsIn.2 fun ν hν => ?_)).symm⟩
      have h1 := mem_innerBondsIn.1 hb ν hν
      exact ⟨h1.1.trans hYW, h1.2.trans hYW⟩
    exact ((hR.interior_local X hX _ _ e).2).trans (hR.gauge_invariant X hX _ ht (hr.1.restrict hY) u hu)
  rotated _ _ _ _ _ _ _ _ _ _ _ := rfl
  norm_le F p t ht := hR.norm_le X hX _ ht

end IsReadPart

end CoreLean.WilsonLoop

end
