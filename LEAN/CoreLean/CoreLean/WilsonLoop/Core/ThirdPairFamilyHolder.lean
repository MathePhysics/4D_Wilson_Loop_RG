module

public import CoreLean.WilsonLoop.Core.BaseFormBounds
public import CoreLean.WilsonLoop.Core.BaseStepLayer
public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.GluedFamilyRegular
public import CoreLean.WilsonLoop.Core.GluedPair
public import CoreLean.WilsonLoop.Core.RelativeHolder

/-!
# First differences of the glued form

Core `prop:third-pair` and `lem:link-product`. On the inner side use the
relative field of the comparison. Away from the logarithm use the original
outer form. On the active layers the two uniform derivative bounds suffice
with the cost of the smallest nonzero lattice distance.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZoneSetup

open Lattices SeqDom SequenceAverages SequenceOperators Transports LatticePaths LatticeKappa Blocks
  WalkLocal PairConcrete RetainedSmallField RetainedVariational RetainedGauge PairTerms

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {N : ℕ} [NeZero N] {G : GaugeGroup N}
  {P : ZoneSetup D G} {B : Values N C.size}

/-- Uniform first differences after the cut-off, in the old unit of the
annulus of `prop:third-pair`(iii). -/
theorem Inputs.thirdPairTwist (H : P.Inputs B)
    {r₀ r₁ f : ℕ → ℝ} (hh : P.h ≤ C.k)
    (houter : ZoneRep D G P.β (fun _ ↦ Finset.univ) P.h P.O (fun _ ↦ 1)
      r₀ r₁ P.CJ B.Wo (P.entry B.Wo) P.U B.Ao B.Fo)
    (hr₀ : ∀ i, 0 ≤ r₀ i) (hr₁ : ∀ i, r₁ i ∈ Set.Icc 0 (1 / 64))
    {u : ℝ} (hu : u ∈ Set.Icc 0 (1 / 2048)) (hu₀ : P.c₀ ≤ u)
    (hu₁ : P.c + 2 * P.κ * P.c + P.κ * P.c₀ ≤ u)
    (hpay : ZoneAllowance P.h r₀ r₁ (fun _ ↦ u) (fun _ ↦ 1) f)
    {x : Site C.size} {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ P.O) :
    C.spacing P.h ^ 2 *
      ‖gradU (C.spacing 0 : ℂ) P.U (P.first B) (μ,ν) x‖ ≤ f P.h * r₁ P.h := by
  have room : ZoneRoom C (fun _ ↦ Finset.univ) P.h P.h P.O P.E P.χ P.c₀ P.c P.κ
      (fun _ ↦ u) := by
    intro i hi _ _ y hy _
    obtain ⟨k,hk,-⟩ := exists_inLayer (S := D.toSeqDom) (Ω := fun i ↦ C.toTorus (P.Ω i))
      (by rw [P.zero]; exact C.toTorus_univ) P.j (y.cast D.size_eq_N0)
    have hl := ((D.inLayer_toTorus_iff (Finset.mem_univ y)).1 hk).2
    rcases P.room k hk.le y hl y hy (by simp) with h | ⟨h,-⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, hu₀, ?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_left hu₁ (C.spacing_pos i).le).trans
          (mul_le_mul_of_nonneg_right (C.spacing_monotone hi) hu.1)
      · exact (mul_le_mul_of_nonneg_left hu₁ (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (C.spacing_pos i).le
            (C.spacing_monotone hi) 2) hu.1)
  have cubes : IsCubeUnion D.toSeqDom (((2 * 0 + 1 : ℕ) : ℝ) * a0 D.toSeqDom)
      (C.toTorus P.O) := by
    have h := (D.isCubeUnion_toTorus_iff (e' := 0) (Nat.zero_le _) (X := P.O)).2
      (CubeGrid.isUnion_of_side_eq_one (g := C.grid 0 (Nat.zero_le _))
        (by rw [Scales.grid_side, pow_zero]) _)
    simp only [sp, pow_zero, one_mul] at h
    simp only [mul_zero, zero_add, Nat.cast_one, one_mul]
    exact h
  have ht := ZoneRep.zoneTwist D P.lie P.complex (k := 0) cubes P.size P.exponent.1
    P.exponent.2 rfl (fun _ _ ↦ Finset.Subset.refl _) hh hpay.factor hr₀ hr₁ P.pos
    houter H.exponent_mem (fun _ ↦ hu)
    (room.twistSize D P.gaugeCut P.deriv (fun _ ↦ hu.1) H.bounds (Finset.Subset.refl _))
    hpay.plaq hpay.form
  have hg := ht.form_grad P.h (x.cast D.size_eq_N0)
    ⟨le_rfl, by rw [C.toScales.toTorus_univ]; trivial, fun h ↦ absurd h (lt_irrefl _)⟩ μ ν
    ((plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus P.O)).2 hp)
  rwa [D.sp_toSeqDom, D.aC_toSeqDom, gradU, Dfw_cast] at hg

/-- The logarithms agree wherever both representations are read. -/
theorem Inputs.thirdPairAgree (H : P.Inputs B) {a : Fin 4 × Site C.size}
    (ha : a ∈ bondsIn P.Z) : B.Ai a.1 a.2 = P.first B a.1 a.2 := by
  obtain ⟨i,hi,-⟩ := exists_inLayer (S := D.toSeqDom) (Ω := fun i ↦ C.toTorus (P.Ω i))
    (by rw [P.zero]; exact C.toTorus_univ) P.j (a.2.cast D.size_eq_N0)
  have hb := (cast_mem_bondsOf_fineSet_iff (D.ef_preimage_toTorus P.Z)).2 ha
  have small {A : Form1 N C.size} {F : SecondEntryForms N C.size}
      (h : P.Holds P.Z P.dZ (P.joined B) A F) : C.spacing 0 * ‖A a.1 a.2‖ ≤ 1 / 2 := by
    have h₁ := h.form_sup i _ hi _ hb
    rw [D.sp_toSeqDom, Form1.cast_apply_cast] at h₁
    exact (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le i)) (norm_nonneg _)).trans
      (h₁.trans ((P.unique i hi.le).trans (by norm_num)))
  obtain ⟨_,_,h₁,h₂⟩ := H.pieces
  have eq := (h₁.rep _ _ hb).symm.trans (h₂.rep _ _ hb)
  rw [D.aC_toSeqDom, Form1.cast_apply_cast, Form1.cast_apply_cast] at eq
  exact eq_of_expU_I_smul_eq (C.spacing_pos 0) (small h₁) (small h₂) (mul_right_cancel eq)

omit [NeZero N] in
private theorem thirdPairIncrement {S : Scales} {U : Config N S.size} {A : Form1 N S.size}
    {i : ℕ} {α t : ℝ} {x z : Site S.size} (hb : IsLinkBound U (S.spacing i) i α x A t)
    {n : ℕ} [NeZero n] (e : S.size = n) (hne : x ≠ z) (hd : d1 x z ≤ S.L ^ i)
    {γ : List (Bond n)} (hγ : IsShortest (x.cast e) (z.cast e) γ) (μ ν : Fin 4) :
    S.spacing i ^ 2 * (((d1 x z : ℝ) / (S.L : ℝ) ^ i) ^ (-α) *
      ‖Ad ((U.cast e).hol γ) (gradU (S.spacing 0 : ℂ) U A (μ,ν) z) -
        gradU (S.spacing 0 : ℂ) U A (μ,ν) x‖) ≤ t := by
  subst e
  rw [mul_left_comm, term_le_iff hne S.L_pos, mul_comm _ t]
  have h := hb.2 z hd γ hγ
  rw [← sq] at h
  exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm
    (fun r ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A r z) -
      gradU (S.spacing 0 : ℂ) U A r x) (μ,ν)) (sq_nonneg _)).trans h

/-- The relative comparison with the real centre, in a smaller layer
unit. The reference transformation is the identity. -/
theorem thirdPairInnerBound {e R' : ℕ} {he' : e ≤ C.mT} [NeZero R']
    {D' : DomainSeq C.toScales e he' R'} {T : Finset (Site C.size)} {m α t : ℝ}
    {U : Config N C.size} {A : Form1 N C.size} {x : Site C.size} {i : ℕ}
    (hrel : D'.HasRelativeComparison G T U A m)
    (hRM : 4 * C.L ≤ R' * C.L ^ e) (hm : 0 ≤ m) (hα : 0 < α) (hα₁ : α < 1)
    (hs : 2 * relativeCost C.toScales α m ≤ 1 / 4194304) (hU : IsGField G U)
    (hX : D'.unitCube x ⊆ T) (hi : i ≤ D'.toDomSeq.sc x)
    (ht : C.spacing i / D'.spacingAt x * (320 * relativeCost C.toScales α m) ≤ t) :
    IsLinkBound U (C.spacing i) i α x A t := by
  have eq : EqOnBondsIn (D'.unitCube x) U ((expMul (C.spacing 0 : ℂ) 0 U).gauge 1) := by
    rw [expMul_zero_left, Config.gauge_one]
  have h := hrel.isLinkBound_relative hRM hm hα hα₁ hs hU hX le_rfl eq
    (fun _ _ Z ↦ by simp only [Pi.one_apply, inv_one, Ad_one]; linarith only [norm_nonneg Z])
    (fun _ _ ↦ by rw [unitNorm_zero]; norm_num)
  have he : AdF1 (fun _ ↦ (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹) A = A := by
    funext μ y
    simp [AdF1, Ad_one]
  simp only [Pi.one_apply, he] at h
  exact (h.smallerUnit hα.le hi).mono ht

/-- Hölder estimate for the form in `joinedBaseForms`. For the reading
of scale `j` take `α = (1 + β_d) / 2` and `t i = ρ.factor s j i * ρ.ρ₁ i`.
The last inequality is used only in balls meeting the transition.
It pays for the Hölder quotient at one fine step. -/
theorem Inputs.thirdPairHolder (H : P.Inputs B) (hZ : P.Z = P.I ∩ P.O)
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) {t : ℕ → ℝ}
    {e R' : ℕ} {he' : e ≤ C.mT} [NeZero R'] {D' : DomainSeq C.toScales e he' R'}
    {T : Finset (Site C.size)} {m : ℝ}
    (hrel : D'.HasRelativeComparison G T P.U B.Ai m)
    (hRM : 4 * C.L ≤ R' * C.L ^ e) (hm : 0 ≤ m)
    (hs : 2 * relativeCost C.toScales α m ≤ 1 / 4194304)
    (hi : ∀ i ≤ P.j, ∀ x ∈ layerOf P.Ω P.j P.X i, x ∈ P.I →
      D'.unitCube x ⊆ T ∧ i ≤ D'.toDomSeq.sc x ∧
      C.spacing i / D'.spacingAt x * (320 * relativeCost C.toScales α m) ≤ t i)
    (ho : HasHolderBound D.toSeqDom α (fun l ↦ C.toTorus (P.Ω l)) P.j (C.toTorus P.O)
      t (P.U.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 B.Ao))
    {r₀ r₁ f : ℕ → ℝ} (hh : P.h ≤ C.k)
    (houter : ZoneRep D G P.β (fun _ ↦ Finset.univ) P.h P.O (fun _ ↦ 1)
      r₀ r₁ P.CJ B.Wo (P.entry B.Wo) P.U B.Ao B.Fo)
    (hr₀ : ∀ i, 0 ≤ r₀ i) (hr₁ : ∀ i, r₁ i ∈ Set.Icc 0 (1 / 64))
    {u : ℝ} (hu : u ∈ Set.Icc 0 (1 / 2048)) (hu₀ : P.c₀ ≤ u)
    (hu₁ : P.c + 2 * P.κ * P.c + P.κ * P.c₀ ≤ u)
    (hpay : ZoneAllowance P.h r₀ r₁ (fun _ ↦ u) (fun _ ↦ 1) f)
    (hactive : ∀ i ≤ P.j, ∀ x ∈ layerOf P.Ω P.j P.X i, ∀ y ∈ P.E, dinf x y ≤ C.L ^ i →
      2 * (C.spacing i / C.spacing P.h) ^ 2 * (f P.h * r₁ P.h) ≤
        (1 / (C.L : ℝ) ^ i) ^ α * t i) :
    HasHolderBound D.toSeqDom α (fun l ↦ C.toTorus (P.Ω l)) P.j (C.toTorus P.X)
      t (P.U.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 (P.joinedFirst B)) := by
  have hU : IsGField G P.U := by
    intro μ x
    have he := H.outer.real_mem μ (x.cast D.size_eq_N0)
    rwa [Config.cast_apply_cast] at he
  have h0 : (fun i ↦ C.toTorus (P.Ω i)) 0 = Set.univ := by
    exact (congrArg C.toScales.toTorus P.zero).trans C.toTorus_univ
  have heq {a : Fin 4 × Site C.size} (ha : a ∈ bondsIn P.I) (ha' : a ∈ bondsIn P.O) :
      B.Ai a.1 a.2 = P.first B a.1 a.2 := by
    obtain ⟨h₁,h₂⟩ := mem_bondsIn.1 ha
    obtain ⟨h₃,h₄⟩ := mem_bondsIn.1 ha'
    apply H.thirdPairAgree
    rw [hZ]
    exact mem_bondsIn.2 ⟨Finset.mem_inter.2 ⟨h₁,h₃⟩, Finset.mem_inter.2 ⟨h₂,h₄⟩⟩
  have localBond {a : Fin 4 × Site C.size} {Z : Finset (Site C.size)}
      (hx : a ∈ bondsIn P.X) (h : siteNbhd {a.2} 2 ∩ P.X ⊆ Z) : a ∈ bondsIn Z :=
    mem_bondsIn.2 ⟨h (Finset.mem_inter.2 ⟨subset_siteNbhd _ _ (Finset.mem_singleton_self _), (mem_bondsIn.1 hx).1⟩),
      h (Finset.mem_inter.2 ⟨mem_siteNbhd.2 ⟨_, Finset.mem_singleton_self _, (dinf_add_unit _ _).trans (by decide)⟩, (mem_bondsIn.1 hx).2⟩)⟩
  have hI {a : Fin 4 × Site C.size} (hx : a ∈ bondsIn P.X) (ha : a ∈ bondsIn P.I) :
      P.joinedFirst B a.1 a.2 = B.Ai a.1 a.2 := by
    unfold joinedFirst
    split_ifs with hz
    · exact (heq ha (localBond hx (P.nearO _ (mem_bondsIn.1 hx).1 (by rw [hz]; norm_num)))).symm
    · rfl
  have hO {a : Fin 4 × Site C.size} (hx : a ∈ bondsIn P.X) (ha : a ∈ bondsIn P.O) :
      P.joinedFirst B a.1 a.2 = P.first B a.1 a.2 := by
    unfold joinedFirst
    split_ifs with hz
    · rfl
    · exact heq (localBond hx (P.nearI _ (mem_bondsIn.1 hx).1 hz)) ha
  intro i x hil μ ν z γ hall hne hd hγ
  obtain ⟨x,rfl⟩ := Site.cast_surjective D.size_eq_N0 x
  obtain ⟨z,rfl⟩ := Site.cast_surjective D.size_eq_N0 z
  have hdist := hd
  rw [d1_cast] at hdist
  have hz : d1 x z ≤ C.L ^ i := hdist
  have hx : d1 x x ≤ d1 x z := by simp [d1_self]
  have hp (y : Site C.size) (hy : d1 x y ≤ d1 x z) (κ l) : plaqCorners y κ l ⊆ P.X :=
    (plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus _)).1
      (hall (y.cast D.size_eq_N0) (by rwa [d1_cast, d1_cast]) κ l)
  have hmem (y) (hy : d1 x y ≤ d1 x z) := (plaqCorners_subset_iff.1 (hp y hy μ ν)).1
  obtain ⟨hij,hl⟩ := (D.inLayer_toTorus_iff (hmem x hx)).1 hil
  have grad {Z : Finset (Site C.size)} {A : Form1 N C.size}
      (he : ∀ {a : Fin 4 × Site C.size}, a ∈ bondsIn P.X → a ∈ bondsIn Z →
        P.joinedFirst B a.1 a.2 = A a.1 a.2)
      (y) (hy : d1 x y ≤ d1 x z) (hp' : plaqCorners y μ ν ⊆ Z) :
      Dfw (C.spacing 0 : ℂ) P.U μ (P.joinedFirst B ν) y =
        Dfw (C.spacing 0 : ℂ) P.U μ (A ν) y := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := plaqCorners_subset_iff.1 hp'
    obtain ⟨ha,hb,hc,hd'⟩ := plaqCorners_subset_iff.1 (hp y hy μ ν)
    rw [Dfw, Dfw, he (a := (ν,y)) (mem_bondsIn.2 ⟨ha,hc⟩) (mem_bondsIn.2 ⟨h₁,h₃⟩),
      he (a := (ν,y + unit _ μ)) (mem_bondsIn.2 ⟨hb,hd'⟩) (mem_bondsIn.2 ⟨h₂,h₄⟩)]
  rw [D.sp_toSeqDom, d1_cast, D.aC_toSeqDom, gradU, Dfw_cast, Dfw_cast]
  by_cases inside : ∀ y, d1 x y ≤ d1 x z → plaqCorners y μ ν ⊆ P.I
  · have hxI := (plaqCorners_subset_iff.1 (inside x hx)).1
    obtain ⟨hsub, hle, hcost⟩ := hi i hij x hl hxI
    have hlink := thirdPairInnerBound hrel hRM hm hα hα₁ hs hU hsub hle hcost
    rw [grad hI z le_rfl (inside z le_rfl), grad hI x hx (inside x hx)]
    exact thirdPairIncrement hlink D.size_eq_N0 (fun e ↦ hne (congrArg _ e)) hz hγ μ ν
  have out (y) (hy : d1 x y ≤ d1 x z) (κ l) : plaqCorners y κ l ⊆ P.O := by
    have near (v) (hv : d1 x v ≤ d1 x z) : siteNbhd {v} 2 ⊆ siteNbhd {x} (C.L ^ i + 2) := by
      intro a ha
      obtain ⟨w,hw,hw'⟩ := mem_siteNbhd.1 ha
      obtain rfl := Finset.mem_singleton.1 hw
      have he := (dinf_comm w x).trans_le ((dinf_le_d1 x w).trans (hv.trans hz))
      exact mem_siteNbhd.2 ⟨x,Finset.mem_singleton_self _, (dinf_triangle _ w _).trans (by omega)⟩
    rcases P.cover x (hmem x hx) i hij hl with ⟨h,-⟩ | ⟨h,-⟩ | ⟨-,h⟩
    · exact absurd (fun v hv ↦ (Finset.subset_inter (plaqCorners_subset_siteNbhd_two (S := C.toScales) v μ ν) (hp v hv μ ν)).trans
        (P.nearI v (hmem v hv) (by rw [h v (hv.trans hz)]; norm_num))) inside
    · exact (Finset.subset_inter (plaqCorners_subset_siteNbhd_two (S := C.toScales) y κ l) (hp y hy κ l)).trans
        (P.nearO y (hmem y hy) (by rw [h y (hy.trans hz)]; norm_num))
    · exact ((plaqCorners_subset_siteNbhd_two (S := C.toScales) y κ l).trans (near y hy)).trans (h.trans P.right)
  rw [grad hO z le_rfl (out z le_rfl μ ν), grad hO x hx (out x hx μ ν)]
  by_cases active : ∃ y ∈ P.E, dinf x y ≤ C.L ^ i
  · obtain ⟨y,hy,hxy⟩ := active
    have ha := hactive i hij x hl y hy hxy
    have bound (v) (hv : d1 x v ≤ d1 x z) :
        C.spacing i ^ 2 * ‖Dfw (C.spacing 0 : ℂ) P.U μ (P.first B ν) v‖ ≤
          (C.spacing i / C.spacing P.h) ^ 2 * (f P.h * r₁ P.h) := by
      have hh' := H.thirdPairTwist hh houter hr₀ hr₁ hu hu₀ hu₁ hpay (out v hv μ ν)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hh' (sq_nonneg _))
      rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (C.spacing_pos _).ne']
      exact le_rfl
    have ht := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans (bound x hx)
    have ht' : 0 ≤ t i := nonneg_of_mul_nonneg_right
      (le_trans (by rw [mul_assoc]; exact mul_nonneg (by norm_num) ht) ha)
      (Real.rpow_pos_of_pos (by have := C.L_pos; positivity) _)
    rw [mul_left_comm, term_le_iff (show x ≠ z from fun e ↦ hne (congrArg _ e)) D.toSeqDom.Lpos]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [G.opNorm_Ad ((isGField_cast D.size_eq_N0).2 hU |>.hol_mem γ), mul_add]
    refine (add_le_add (bound z le_rfl) (bound x hx)).trans ?_
    rw [← two_mul, ← mul_assoc]
    apply ha.trans
    have hd' : 1 ≤ (d1 x z : ℝ) := by
      exact_mod_cast (d1_pos (show x ≠ z from fun e ↦ hne (congrArg _ e)))
    have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right hd' (pow_pos hL i).le) hα.le) ht'
  · have outside (y) (hy : d1 x y ≤ d1 x z) :
        Dfw (C.spacing 0 : ℂ) P.U μ (P.first B ν) y =
          Dfw (C.spacing 0 : ℂ) P.U μ (B.Ao ν) y := by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := plaqCorners_subset_iff.1 (out y hy μ ν)
      have hr := P.room i hij x (layerOf_mono _ _ (Finset.subset_univ _) _ hl) y h₁
        ((dinf_le_d1 x y).trans (hy.trans hz))
      have hχ := hr.resolve_right (fun h ↦ active ⟨y,h.1 y h₁ (by simp),
        (dinf_le_d1 x y).trans (hy.trans hz)⟩)
      have zero (v) (hv : v ∈ P.O) (hd : dinf v y ≤ 2) : P.exponentForm B v = 0 := by
        simp [exponentForm, hmul, hχ v hv hd]
      have small {v} (hv : (ν,v) ∈ bondsIn P.O) : C.spacing 0 * ‖B.Ao ν v‖ ≤ 1 / 32 := by
        obtain ⟨l,hl,-⟩ := exists_inLayer (S := D.toSeqDom) (Ω := fun i ↦ C.toTorus (P.Ω i)) h0 P.j (v.cast D.size_eq_N0)
        have h := H.outer.form_sup _ _ hl ν
          ((cast_mem_bondsOf_fineSet_iff (D.ef_preimage_toTorus _)).2 hv)
        rw [D.sp_toSeqDom, Form1.cast_apply_cast] at h
        exact (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le _))
          (norm_nonneg _)).trans (h.trans ((mul_le_of_le_one_left (P.small l).1
            (P.outer.factor l).2).trans ((P.small l).2.trans (by norm_num))))
      have a := (twistedFirst_zero_near (b := (ν,y)) (W := B.Wo) (A := B.Ao)
        (C.spacing_pos 0) (zero y h₁ (by simp)) (zero _ h₃ ((dinf_add_unit _ _).trans (by decide)))
        (small (mem_bondsIn.2 ⟨h₁,h₃⟩))).2
      have b := (twistedFirst_zero_near (b := (ν,y + unit _ μ)) (W := B.Wo) (A := B.Ao)
        (C.spacing_pos 0) (zero _ h₂ ((dinf_add_unit _ _).trans (by decide)))
        (zero _ h₄ ((dinf_triangle _ (y + unit _ μ) _).trans
          (Nat.add_le_add (dinf_add_unit _ _) (dinf_add_unit _ _))))
        (small (mem_bondsIn.2 ⟨h₂,h₄⟩))).2
      unfold first
      rw [Dfw, Dfw, a, b]
    have hb := ho i _ hil μ ν _ γ (by
      intro y hy κ l
      obtain ⟨y,rfl⟩ := Site.cast_surjective D.size_eq_N0 y
      rw [d1_cast, d1_cast] at hy
      exact (plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus _)).2 (out y hy κ l)) hne hd hγ
    rw [D.sp_toSeqDom, d1_cast, D.aC_toSeqDom, gradU, Dfw_cast, Dfw_cast] at hb
    rw [outside x hx, outside z le_rfl]
    exact hb

end CoreLean.WilsonLoop.ZoneSetup
