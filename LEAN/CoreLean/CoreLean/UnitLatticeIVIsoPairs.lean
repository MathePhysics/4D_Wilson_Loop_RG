module

public import CoreLean.UnitLatticeIVIsoGam

@[expose] public section

/-! # The proof of `thm:unit-lattice`(iv)(b): the conditions of the transports at the pairs of (iii)

The transports of the averages under an isometry `r` need, at the bonds of the cones below the bonds of the layers,
conditions on the averaged configuration and on its transport (`BondIso`, the loops of the reflected bonds of the
transport within `¼`). The holonomies of `r_lMˡ(W)` along the images of the paths are those of `Mˡ(W)` along the
paths; where `Mˡ(W)` is `e^{iX}` on the box of a bond, its transport is `e^{iX''}` on the box of the image, with
`X'' = isoForm X` at the trivial configuration and `‖X''‖ ≤ ‖X‖` (`config_UX`, `isoForm_oneC_norm_le`), so the conditions
at both bonds come from one polydisc (`polydiscQ_all`: the conditions of holomorphy of `Cond` and the loops within `¼`,
by continuity at `X = 0` and the transfer from the reference torus). -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RelativeAverage

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The loops within `r` of `id` -/

section Within

variable {n : ℕ} [NeZero n]

/-- **The loops of the bond `(y, y + Le_μ)` within `r` of `id`**. -/
def LoopsWithin (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) (r : ℝ) : Prop :=
  ∀ x Γ Γ', ‖(((V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h)
    x Γ Γ')) : GLN) : Mat) - 1‖ < r

/-- `LoopsWithin` is local: the loops lie in `B(c₋) ∪ B(c₊)`. -/
lemma loopsWithin_local {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4} {V V' : Config N n}
    (hVV : ∀ ν z, (Bm y h z ∨ Bp y h μ z) → (Bm y h (z + unit n ν) ∨ Bp y h μ (z + unit n ν)) →
      V ν z = V' ν z) (r : ℝ) : LoopsWithin V y μ h r ↔ LoopsWithin V' y μ h r := by
  have hval := val_eq_of_pos (S := fun z => Bm y h z ∨ Bp y h μ z) hVV
  have hpath : ∀ γ : List (Bond n), (∀ t ∈ γ, (Bm y h t.site ∨ Bp y h μ t.site) ∧
      (Bm y h t.plus ∨ Bp y h μ t.plus)) → V.hol γ = V'.hol γ := fun γ hγ =>
    hol_congr_of γ fun t ht => hval t (hγ t ht).1 (hγ t ht).2
  have hrv : ∀ γ : List (Bond n), (∀ t ∈ γ, (Bm y h t.site ∨ Bp y h μ t.site) ∧
      (Bm y h t.plus ∨ Bp y h μ t.plus)) → ∀ t ∈ rv γ, (Bm y h t.site ∨ Bp y h μ t.site) ∧
      (Bm y h t.plus ∨ Bp y h μ t.plus) := fun γ hγ t ht => by
    have := hγ _ (mem_rv_iff.1 ht)
    rw [Bond.rev_site, Bond.rev_plus] at this
    exact ⟨this.2, this.1⟩
  have hseg : ∀ t ∈ segZ μ y ((2 * h + 1 : ℕ) : ℤ), (Bm y h t.site ∨ Bp y h μ t.site) ∧
      (Bm y h t.plus ∨ Bp y h μ t.plus) := by
    have := (paths_in (y := y) hn μ (inM_zero h) [] List.nodup_nil).2.2
    rwa [ofs_zero] at this
  have hloop : ∀ x Γ Γ', V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h)
      (ordG h) x Γ Γ') = V'.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h)
      (ordG h) x Γ Γ') := fun x Γ Γ' => by
    refine hpath _ fun t ht => ?_
    have hnd : ∀ Γ : Ords (offP h x), (ordG h x Γ).Nodup := fun Γ => (ordG_perm h x Γ).nodup_iff.2 (by decide)
    simp only [lpath, List.mem_append] at ht
    rcases ht with ((ht | ht) | ht) | ht
    · exact (paths_in hn μ (offP_inM h x) _ (hnd Γ)).1 t ht
    · exact (paths_in hn μ (offP_inM h x) [] List.nodup_nil).2.2 t ht
    · exact hrv _ (paths_in hn μ (offP_inM h x) _ (hnd Γ')).2.1 t ht
    · exact hrv _ hseg t ht
  simp only [LoopsWithin, hloop]

/-- `LoopsWithin` transfers between agreeing data. -/
lemma loopsWithin_agree {n' : ℕ} [NeZero n'] {h : ℕ} {V : Config N n} {B : Fin 4 → Site n → Mat} {y : Site n}
    {V' : Config N n'} {B' : Fin 4 → Site n' → Mat} {y' : Site n'} (μ : Fin 4) (hA : Agree h V B y V' B' y')
    (r : ℝ) : LoopsWithin V y μ h r ↔ LoopsWithin V' y' μ h r := by
  have hl : ∀ x Γ Γ', V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h)
      (ordG h) x Γ Γ') = V'.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y' μ (2 * h + 1) (offP h)
      (ordG h) x Γ Γ') := fun x Γ Γ' => by
    rw [lpath_map, lpath_map, hol_map, hol_map]
    exact (holI_agree hA _ (ilpath_inR μ h x Γ Γ')).1
  simp only [LoopsWithin, hl]

/-- **The loops of `e^{iX}` are within `r` of `id` near `X = 0`**. -/
lemma eventually_loopsWithin_UX (y : Site n) (μ : Fin 4) (h : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p in 𝓝 (0 : PairSp N n), LoopsWithin (UX (N := N) p.1) y μ h r :=
  eventually_all.2 fun x => eventually_all.2 fun Γ => eventually_all.2 fun Γ' =>
    ContinuousAt.eventually_lt (g := fun _ => r)
      ((hol_differentiableAt (fun p : PairSp N n => UX (N := N) p.1) (UX_hV 0) _).continuousAt.sub
        continuousAt_const).norm continuousAt_const (by simp [UX_zero, hol_oneC, hr])

/-- **The conditions of holomorphy with the loops of `e^{iX}` within `¼`**. -/
def CondQ (y : Site n) (μ : Fin 4) (h : ℕ) (p : PairSp N n) : Prop :=
  Cond (N := N) y μ h p ∧ LoopsWithin (UX (N := N) p.1) y μ h (1 / 4)

theorem exists_polydiscQ (y : Site n) (μ : Fin 4) (h : ℕ) :
    ∃ ci : ℝ, 0 < ci ∧ ∀ p : PairSp N n, ‖p‖ < ci → CondQ (N := N) y μ h p := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((eventually_cond (N := N) y μ h).and
    (eventually_loopsWithin_UX (N := N) y μ h (by norm_num : (0 : ℝ) < 1 / 4)))
  exact ⟨ε, hε, fun p hp => hball (by rw [dist_zero_right]; exact hp)⟩

/-- `LoopsWithin` is invariant under unitary gauge transformations. -/
lemma loopsWithin_gauge {V : Config N n} {u : Site n → GLN} (hu : ∀ z, ((u z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {y : Site n} {μ : Fin 4} {h : ℕ} (r : ℝ) : LoopsWithin (V.gauge u) y μ h r ↔ LoopsWithin V y μ h r := by
  simp only [LoopsWithin, hol_lpath_gauge, norm_Ad_sub_one (hu y)]

/-- **`GoodAt` at both ends of a bond depends only on its box**. -/
lemma goodAt_ends_local {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4} {V V' : Config N n}
    (hVV : ∀ ν z, BoxBond y h μ ν z → V ν z = V' ν z) :
    (GoodAt V y h ↔ GoodAt V' y h) ∧ (GoodAt V (cPlus y μ h) h ↔ GoodAt V' (cPlus y μ h) h) :=
  ⟨goodAt_local hn fun ν z h1 h2 => hVV ν z ⟨Or.inl h1, Or.inl h2⟩,
    goodAt_local hn fun ν z h1 h2 => hVV ν z ⟨Or.inr (bp_of_bm_plus hn h1), Or.inr (bp_of_bm_plus hn h2)⟩⟩

theorem condQ_of_ref {y : Site n} {μ : Fin 4} {h : ℕ} {X B : Fin 4 → Site n → Mat}
    (hc : CondQ (N := N) (0 : Site (4 * h + 2)) μ h (refForm h X y, refForm h B y)) :
    CondQ (N := N) y μ h (X, B) := by
  refine ⟨cond_of_ref hc.1, ?_⟩
  have hA := agree_ref h (UX (N := N) X) B y
  rw [refConfig_UX] at hA
  exact (loopsWithin_agree μ hA (1 / 4)).2 hc.2

end Within

/-- **One polydisc for all tori, bonds and directions**, with the loops of `e^{iX}` within `¼`. -/
theorem polydiscQ_all (h : ℕ) :
    ∃ ci : ℝ, 0 < ci ∧ ∀ (μ : Fin 4) {n : ℕ} [NeZero n] (y : Site n) (X B : Fin 4 → Site n → Mat),
      ‖X‖ < ci → ‖B‖ < ci → CondQ (N := N) y μ h (X, B) := by
  have hcg : ∀ μ : Fin 4, ∃ ci : ℝ, 0 < ci ∧ ∀ {n : ℕ} [NeZero n] (y : Site n) (X B : Fin 4 → Site n → Mat),
      ‖X‖ < ci → ‖B‖ < ci → CondQ (N := N) y μ h (X, B) := fun μ => by
    obtain ⟨ci, hci, hP⟩ := exists_polydiscQ (N := N) (0 : Site (4 * h + 2)) μ h
    refine ⟨ci, hci, fun {n} _ y X B hX hB => condQ_of_ref (hP _ ?_)⟩
    rw [Prod.norm_def]
    exact max_lt ((norm_refForm_le h y X).trans_lt hX) ((norm_refForm_le h y B).trans_lt hB)
  choose cf hcf hP using hcg
  refine ⟨min (min (cf 0) (cf 1)) (min (cf 2) (cf 3)),
    lt_min (lt_min (hcf 0) (hcf 1)) (lt_min (hcf 2) (hcf 3)), fun μ n _ y X B hX hB => ?_⟩
  have hle : min (min (cf 0) (cf 1)) (min (cf 2) (cf 3)) ≤ cf μ := by
    fin_cases μ
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  exact hP μ y X B (hX.trans_le hle) (hB.trans_le hle)

end RelativeAverage

namespace RetainedSmallField
namespace SignedPerm

open AverageHolo LatticePaths BlockPaths RelativeAverage AxialReference RegularAverages

variable {N : ℕ} {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The transport of `e^{iX}` -/

section Trivial

variable (P : SignedPerm) [NeZero n]

/-- The trivial configuration is transported to itself. -/
lemma config_oneC (t : Site n) : P.config t (oneC (N := N)) = oneC := by
  funext ν y
  simp only [config, oneC]
  split_ifs <;> simp

/-- The transport at the trivial configuration does not increase the norm. -/
lemma isoForm_oneC_norm_le (t : Site n) (X : Form1 N n) :
    ‖RetainedUnit.isoForm P t (oneC (N := N)) X‖ ≤ ‖X‖ := by
  have hle : ∀ μ z, ‖X μ z‖ ≤ ‖X‖ := fun μ z => (norm_le_pi_norm (X μ) z).trans (norm_le_pi_norm X μ)
  have h1 : ∀ a b, ((oneC (N := N) : Config N n) a b)⁻¹ = 1 := fun a b => _root_.inv_one
  have hpt : ∀ ν y, ‖RetainedUnit.isoForm P t (oneC (N := N)) X ν y‖ ≤ ‖X‖ := fun ν y => by
    show ‖P.form oneC X ν (y - t)‖ ≤ ‖X‖
    unfold form
    split_ifs
    · rw [norm_neg, h1, Ad_one]
      exact hle _ _
    · exact hle _ _
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ν =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (hpt ν)

/-- **`r(e^{iX}) = e^{iX''}`**, `X''` the transport of `X` at the trivial configuration (`moveC_config`). -/
lemma config_UX (t : Site n) (X : Form1 N n) :
    P.config t (UX X) = UX (RetainedUnit.isoForm P t (oneC (N := N)) X) := by
  unfold UX
  rw [P.moveC_config, P.config_oneC]

/-- The value of the transport at the image of a bond. -/
lemma config_at_bondImg (t : Site n) (V : Config N n) (b : Fin 4 × Site n) :
    P.config t V (P.bondImg t b).1 (P.bondImg t b).2 = if P.neg b.1 then (V b.1 b.2)⁻¹ else V b.1 b.2 := by
  obtain ⟨μ, z⟩ := b
  by_cases hf : P.neg μ = true
  · have hw : P.apply z + t - unit n (P.σ μ) + unit n (P.σ μ) - t = P.apply z := by abel
    simp only [bondImg, hf, ↓reduceIte, config, Equiv.symm_apply_apply, hw, inv_apply']
  · simp only [bondImg, hf, Bool.false_eq_true, ↓reduceIte, config, Equiv.symm_apply_apply, add_sub_cancel_right,
      inv_apply']

/-- **The transport of a gauge transformation**: `r(V^u) = (rV)^{u∘r⁻¹}`. -/
lemma config_gauge (t : Site n) (V : Config N n) (u : Site n → GLN) :
    P.config t (V.gauge u) = (P.config t V).gauge (fun y => u (P.inv (y - t))) := by
  funext ν y
  have hshift : P.inv (y + unit n ν - t) = P.inv (y - t) + P.inv (unit n ν) := by
    rw [← P.inv_add]; congr 1; abel
  simp only [config, Config.gauge]
  by_cases hf : P.neg (P.σ.symm ν) = true
  · have hu : P.inv (unit n ν) = -unit n (P.σ.symm ν) := by rw [P.inv_unit, if_pos hf]
    have e1 : P.inv (y + unit n ν - t) + unit n (P.σ.symm ν) = P.inv (y - t) := by rw [hshift, hu]; abel
    rw [if_pos hf, if_pos hf, e1]
    group
  · have hu : P.inv (unit n ν) = unit n (P.σ.symm ν) := by rw [P.inv_unit, if_neg hf]
    have e1 : P.inv (y - t) + unit n (P.σ.symm ν) = P.inv (y + unit n ν - t) := by rw [hshift, hu]
    rw [if_neg hf, if_neg hf, e1]

/-- **Agreement on the box of a bond is transported to agreement on the box of its image**. -/
lemma config_agree_box {h : ℕ} (hn : 4 * h + 2 ≤ n) (t y : Site n) (μ : Fin 4) {V V' : Config N n}
    (hVV : ∀ ν z, BoxBond y h μ ν z → V ν z = V' ν z) :
    ∀ ν' z', BoxBond (P.cImg t y μ h) h (P.σ μ) ν' z' → P.config t V ν' z' = P.config t V' ν' z' := by
  intro ν' z' hb
  obtain ⟨b, hbi⟩ : ∃ b, P.bondImg t b = (ν', z') :=
    ⟨(P.bondEquiv t).symm (ν', z'), (P.bondEquiv t).apply_symm_apply _⟩
  have hb' : BoxBond y h μ b.1 b.2 := (P.boxBond_iso hn t y μ b).1 (by rw [hbi]; exact hb)
  have e1 : ν' = (P.bondImg t b).1 := by rw [hbi]
  have e2 : z' = (P.bondImg t b).2 := by rw [hbi]
  rw [e1, e2, P.config_at_bondImg, P.config_at_bondImg, hVV b.1 b.2 hb']

/-- The images of the ends of a bond are the ends of the image bond `(cImg, σμ)`. -/
lemma ends_img (t y : Site n) (μ : Fin 4) (h : ℕ) :
    (P.apply y + t = P.cImg t y μ h ∨ P.apply y + t = cPlus (P.cImg t y μ h) (P.σ μ) h) ∧
    (P.apply (cPlus y μ h) + t = P.cImg t y μ h ∨
      P.apply (cPlus y μ h) + t = cPlus (P.cImg t y μ h) (P.σ μ) h) := by
  by_cases hf : P.neg μ = true
  · have hc : P.cImg t y μ h = P.cNeg t y μ h := by simp only [cImg, hf, ↓reduceIte]
    rw [hc, P.cPlus_cNeg, P.iso_cPlus_neg t y μ h hf]
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  · have hf' : P.neg μ = false := by simpa using hf
    have hc : P.cImg t y μ h = P.apply y + t := by simp only [cImg, hf, Bool.false_eq_true, ↓reduceIte]
    rw [hc, P.cPlus_iso t y μ h hf']
    exact ⟨Or.inl rfl, Or.inr rfl⟩

/-- **`BondIso` and the loops at the image depend only on the box of the bond** (`config_agree_box`). -/
lemma bondIso_congr {h : ℕ} (hn : 4 * h + 2 ≤ n) (t y : Site n) (μ : Fin 4) {V V' : Config N n}
    (hVV : ∀ ν z, BoxBond y h μ ν z → V ν z = V' ν z) (hb : P.BondIso t V y μ h)
    (hl : LoopsWithin (P.config t V) (P.cImg t y μ h) (P.σ μ) h (1 / 4)) :
    P.BondIso t V' y μ h ∧ LoopsWithin (P.config t V') (P.cImg t y μ h) (P.σ μ) h (1 / 4) := by
  have hW := P.config_agree_box hn t y μ hVV
  have e := goodAt_ends_local hn hVV
  have e' := goodAt_ends_local hn hW
  have key : ∀ w, (w = P.cImg t y μ h ∨ w = cPlus (P.cImg t y μ h) (P.σ μ) h) →
      (GoodAt (P.config t V) w h ↔ GoodAt (P.config t V') w h) := by
    rintro w (rfl | rfl)
    · exact e'.1
    · exact e'.2
  have hlW : ∀ r, LoopsWithin (P.config t V) (P.cImg t y μ h) (P.σ μ) h r ↔
      LoopsWithin (P.config t V') (P.cImg t y μ h) (P.σ μ) h r :=
    fun r => loopsWithin_local hn (fun ν z h1 h2 => hW ν z ⟨h1, h2⟩) r
  have hlG : LoopsGood (P.config t V) (P.cImg t y μ h) (P.σ μ) h ↔
      LoopsGood (P.config t V') (P.cImg t y μ h) (P.σ μ) h :=
    loopsGood_local hn fun ν z h1 h2 => hW ν z ⟨h1, h2⟩
  have hE := P.ends_img t y μ h
  refine ⟨⟨e.1.1 hb.good0, e.2.1 hb.good1, (loopsGood_local hn fun ν z h1 h2 => hVV ν z ⟨h1, h2⟩).1 hb.loops,
    (key _ hE.1).1 hb.good0', (key _ hE.2).1 hb.good1', fun hf => ?_, fun hf => ?_⟩, (hlW _).1 hl⟩
  · have hc : P.cImg t y μ h = P.apply y + t := by simp only [cImg, hf, Bool.false_eq_true, ↓reduceIte]
    have h1 := hb.loops_pos hf
    rw [← hc] at h1 ⊢
    exact hlG.1 h1
  · have hc : P.cImg t y μ h = P.cNeg t y μ h := by simp only [cImg, hf, ↓reduceIte]
    have h1 : LoopsWithin (P.config t V) (P.cNeg t y μ h) (P.σ μ) h (1 / 4) := hb.loops_neg hf
    rw [← hc] at h1
    have h2 := (hlW _).1 h1
    rw [hc] at h2
    exact h2

/-- **`BondIso` and the loops at the image are invariant under unitary gauge transformations** (`config_gauge`). -/
lemma bondIso_gauge (t y : Site n) (μ : Fin 4) (h : ℕ) (V : Config N n) (w : Site n → GLN)
    (hw : ∀ z, ((w z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (hb : P.BondIso t V y μ h)
    (hl : LoopsWithin (P.config t V) (P.cImg t y μ h) (P.σ μ) h (1 / 4)) :
    P.BondIso t (V.gauge w) y μ h ∧ LoopsWithin (P.config t (V.gauge w)) (P.cImg t y μ h) (P.σ μ) h (1 / 4) := by
  have hw' : ∀ z, (((fun y => w (P.inv (y - t))) z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun z => hw _
  refine ⟨⟨(goodAt_gauge hw).2 hb.good0, (goodAt_gauge hw).2 hb.good1, (loopsGood_gauge hw).2 hb.loops, ?_, ?_,
    fun hf => ?_, fun hf => ?_⟩, ?_⟩
  · rw [P.config_gauge]; exact (goodAt_gauge hw').2 hb.good0'
  · rw [P.config_gauge]; exact (goodAt_gauge hw').2 hb.good1'
  · rw [P.config_gauge]; exact (loopsGood_gauge hw').2 (hb.loops_pos hf)
  · rw [P.config_gauge]
    exact (loopsWithin_gauge hw' (1 / 4)).2 (hb.loops_neg hf)
  · rw [P.config_gauge]; exact (loopsWithin_gauge hw' _).2 hl

end Trivial

/-- **The conditions of the transport at a bond where the configuration is `e^{iX}` on its box**: for `X` small,
`BondIso` holds and the loops of the transport at the image are within `¼` (`polydiscQ_all` at `(y, μ)` and at the
image `(cImg, σμ)` with `X''`, `goodAt_local`, `loopsGood_local`, `loopsWithin_local`). -/
theorem bondIso_of_UX (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : SignedPerm) {n : ℕ} [NeZero n], 4 * h + 2 ≤ n → ∀ (t y : Site n) (μ : Fin 4)
      (V : Config N n) (X : Form1 N n), ‖X‖ < c → (∀ ν z, BoxBond y h μ ν z → V ν z = UX X ν z) →
      P.BondIso t V y μ h ∧ LoopsWithin (P.config t V) (P.cImg t y μ h) (P.σ μ) h (1 / 4) := by
  obtain ⟨c, hc, hP⟩ := polydiscQ_all (N := N) h
  refine ⟨c, hc, fun P n _ hn t y μ V X hX hV => ?_⟩
  have h0 : ‖(0 : Form1 N n)‖ < c := by rw [norm_zero]; exact hc
  have hq := hP μ y X 0 hX h0
  have hq' := hP (P.σ μ) (P.cImg t y μ h) _ 0 ((P.isoForm_oneC_norm_le t X).trans_lt hX) h0
  -- the configuration and its transport on the two boxes
  have hW : ∀ ν z, BoxBond (P.cImg t y μ h) h (P.σ μ) ν z →
      P.config t V ν z = UX (RetainedUnit.isoForm P t (oneC (N := N)) X) ν z := fun ν z hb => by
    rw [← P.config_UX]
    exact P.config_agree_box hn t y μ hV ν z hb
  have g0 : GoodAt V y h := (goodAt_local hn fun ν z h1 h2 => hV ν z ⟨Or.inl h1, Or.inl h2⟩).2 hq.1.g0
  have g1 : GoodAt V (cPlus y μ h) h := (goodAt_local hn fun ν z h1 h2 =>
    hV ν z ⟨Or.inr (bp_of_bm_plus hn h1), Or.inr (bp_of_bm_plus hn h2)⟩).2 hq.1.g1
  have l0 : LoopsGood V y μ h := (loopsGood_local hn fun ν z h1 h2 => hV ν z ⟨h1, h2⟩).2 hq.1.l0
  have g0' : GoodAt (P.config t V) (P.cImg t y μ h) h :=
    (goodAt_local hn fun ν z h1 h2 => hW ν z ⟨Or.inl h1, Or.inl h2⟩).2 hq'.1.g0
  have g1' : GoodAt (P.config t V) (cPlus (P.cImg t y μ h) (P.σ μ) h) h := (goodAt_local hn fun ν z h1 h2 =>
    hW ν z ⟨Or.inr (bp_of_bm_plus hn h1), Or.inr (bp_of_bm_plus hn h2)⟩).2 hq'.1.g1
  have l0' : LoopsGood (P.config t V) (P.cImg t y μ h) (P.σ μ) h :=
    (loopsGood_local hn fun ν z h1 h2 => hW ν z ⟨h1, h2⟩).2 hq'.1.l0
  have l4' : LoopsWithin (P.config t V) (P.cImg t y μ h) (P.σ μ) h (1 / 4) :=
    (loopsWithin_local hn (fun ν z h1 h2 => hW ν z ⟨h1, h2⟩) (1 / 4)).2 hq'.2
  refine ⟨⟨g0, g1, l0, ?_, ?_, fun hf => ?_, fun hf => ?_⟩, l4'⟩
  · by_cases hf : P.neg μ = true
    · have hc' : P.cImg t y μ h = P.cNeg t y μ h := by simp only [cImg, hf, ↓reduceIte]
      rw [hc', P.cPlus_cNeg] at g1'
      exact g1'
    · have hc' : P.cImg t y μ h = P.apply y + t := by simp only [cImg, hf, Bool.false_eq_true, ↓reduceIte]
      rwa [hc'] at g0'
  · by_cases hf : P.neg μ = true
    · have hc' : P.cImg t y μ h = P.cNeg t y μ h := by simp only [cImg, hf, ↓reduceIte]
      rw [P.iso_cPlus_neg t y μ h hf, ← hc']
      exact g0'
    · have hf' : P.neg μ = false := by simpa using hf
      have hc' : P.cImg t y μ h = P.apply y + t := by simp only [cImg, hf, Bool.false_eq_true, ↓reduceIte]
      rw [hc', P.cPlus_iso t y μ h hf'] at g1'
      exact g1'
  · have hc' : P.cImg t y μ h = P.apply y + t := by simp only [cImg, hf, Bool.false_eq_true, ↓reduceIte]
    rwa [hc'] at l0'
  · have hc' : P.cImg t y μ h = P.cNeg t y μ h := by simp only [cImg, hf, ↓reduceIte]
    rw [hc'] at l4'
    exact l4'

/-- **The conditions of the transport at a bond for a gauge field with small plaquettes moved by a small field on its
box**: in the axial gauge from the first end the configuration is `e^{iX}` on the box with `X` small
(`reduce_box_supp`), `bondIso_of_UX` applies there, and the gauge is undone (`bondIso_gauge`). -/
theorem bondIso_of_core (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : SignedPerm) {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n →
      ∀ (t y : Site n) (μ : Fin 4) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
      (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
        hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
      ∀ A' : Form1 N n, (∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ α₁) →
        P.BondIso t (moveC U A') y μ h ∧
          LoopsWithin (P.config t (moveC U A')) (P.cImg t y μ h) (P.σ μ) h (1 / 4) := by
  obtain ⟨ci, hci, hP⟩ := bondIso_of_UX (N := N) h
  have hK4 : 4 ≤ redK N h := four_le_redK N h
  have hKpos : 0 < redK N h := by linarith
  refine ⟨min (1 / (8 * redK N h)) (ci / (2 * redK N h)),
    lt_min (by positivity) (by positivity), ?_⟩
  intro P n _ U hU hn t y μ α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A' hA
  classical
  obtain ⟨X, hXc, -, hag, -, -⟩ := reduce_box_supp hU hn y μ hα₀ hα₁ hα₀c hα₁c (min_le_left _ _) hplq A' hA
  have hX : ‖X‖ < ci := by
    have h1 : redK N h * min (1 / (8 * redK N h)) (ci / (2 * redK N h)) ≤ ci / 2 := by
      calc redK N h * min (1 / (8 * redK N h)) (ci / (2 * redK N h)) ≤ redK N h * (ci / (2 * redK N h)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hKpos.le
        _ = ci / 2 := by field_simp
    linarith
  obtain ⟨hb, hl⟩ := hP P (by omega) t y μ ((moveC U A').gauge (uG U y h)) X hX hag
  have hu' : ∀ z, ((((uG U y h z)⁻¹ : GLN) : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun z =>
    SupportCont.unitary_inv (hol_unitary' U hU _)
  obtain ⟨hb', hl'⟩ := P.bondIso_gauge t y μ h _ (fun z => (uG U y h z)⁻¹) hu' hb hl
  have e : ((moveC U A').gauge (uG U y h)).gauge (fun z => (uG U y h z)⁻¹) = moveC U A' := by
    funext i x
    simp only [Config.gauge, inv_inv]
    group
  rw [e] at hb' hl'
  exact ⟨hb', hl'⟩

/-! ### The cone conditions on the preimage side -/

section Cone

open MultiscaleAverages

variable (P : SignedPerm) (h m k : ℕ)

/-- A point of `B(c)` is `c + v` with `v` an offset of the block. -/
lemma bm_iff_ofs [NeZero n] (hn : 4 * h + 2 ≤ n) (y x : Site n) : Bm y h x ↔ ∃ v, InM h v ∧ ofs y v = x := by
  constructor
  · intro hx
    exact ⟨rep y h x, hx, CoreLean.StraightExtension.ofs_rep y h x⟩
  · rintro ⟨v, hv, rfl⟩
    have hr : ∀ σ, -(h : ℤ) ≤ v σ ∧ v σ ≤ n - 1 - h := fun σ => by
      have hn' : (4 * h + 2 : ℤ) ≤ n := by exact_mod_cast hn
      exact ⟨(hv σ).1, by linarith [(hv σ).2]⟩
    unfold Bm
    rw [rep_ofs y h hr]
    exact hv

/-- **The block of the image of a centre is the image of its block**. -/
lemma bm_iso [NeZero n] (hn : 4 * h + 2 ≤ n) (t c w : Site n) :
    Bm (P.apply c + t) h (P.apply w + t) ↔ Bm c h w := by
  have hofs : ∀ v, ofs (P.apply c + t) (P.intP v) = P.apply (ofs c v) + t := fun v => by
    rw [P.apply_ofs, ofs_add_right]
  rw [bm_iff_ofs h hn, bm_iff_ofs h hn]
  constructor
  · rintro ⟨v', hv', hx⟩
    refine ⟨P.intPinv v', (P.inM_intP _).1 (by rw [intP_intPinv]; exact hv'), ?_⟩
    rw [← P.intP_intPinv v', hofs] at hx
    exact (P.siteEquiv t).injective hx
  · rintro ⟨v, hv, rfl⟩
    exact ⟨P.intP v, (P.inM_intP v).2 hv, hofs v⟩

/-- The first end of the preimage of the image of a bond is its first end. -/
lemma preB_bondImg [NeZero n] (t' : Site n) (κ : Fin 4) (y : Site n) : P.preB t' κ (P.bondImg t' (κ, y)).2 = y := by
  by_cases hf : P.neg κ = true
  · have hw : P.apply y + t' - unit n (P.σ κ) - t' + unit n (P.σ κ) = P.apply y := by abel
    simp only [preB, bondImg, hf, ↓reduceIte, hw, inv_apply']
  · simp only [preB, bondImg, hf, Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right, inv_apply']

/-- A bond of the box of the image of a bond is the image of a bond of its box. -/
lemma image_boxBond [NeZero n] (hn : 4 * h + 2 ≤ n) (t c : Site n) (κ : Fin 4) {ν : Fin 4} {z : Site n}
    (hb : BoxBond (P.cImg t c κ h) h (P.σ κ) ν z) :
    ∃ b : Fin 4 × Site n, BoxBond c h κ b.1 b.2 ∧ P.bondImg t b = (ν, z) := by
  obtain ⟨b, hbi⟩ : ∃ b, P.bondImg t b = (ν, z) :=
    ⟨(P.bondEquiv t).symm (ν, z), (P.bondEquiv t).apply_symm_apply _⟩
  exact ⟨b, (P.boxBond_iso hn t c κ b).1 (by rw [hbi]; exact hb), hbi⟩

/-- **The cone condition of the isometry at a bond `(κ, y)` of the level `j`**, on the preimage side: `BondIso` at the
bond of the averaged configuration below, the loops of its transport at the image within `¼`, recursively at the
bonds of its box. -/
def ConeIso (U : Config N (nn h m k 0)) (t : ∀ j, Site (nn h m k j)) : (j : ℕ) → Fin 4 → Site (nn h m k j) → Prop
  | 0, _, _ => True
  | j + 1, κ, y => P.BondIso (t j) (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (up h m k j y) κ h ∧
      LoopsWithin (P.config (t j) (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j))
        (P.cImg (t j) (up h m k j y) κ h) (P.σ κ) h (1 / 4) ∧
      ∀ ν z, BoxBond (up h m k j y) h κ ν z → ConeIso U t j ν z

/-- **The cone condition of the isometry at a site `y` of the level `j`**, on the preimage side: the transports from
the centre at `Mʲ(U)` and from its image at `r_jMʲ(U)` are good, `ConeIso` at the bonds of the block of the centre,
recursively at the points of the block. -/
def ConeIsoP (U : Config N (nn h m k 0)) (t : ∀ j, Site (nn h m k j)) : (j : ℕ) → Site (nn h m k j) → Prop
  | 0, _ => True
  | j + 1, y => (GoodAt (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (up h m k j y) h ∧
        GoodAt (P.config (t j) (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j))
          (P.apply (up h m k j y) + t j) h) ∧
      (∀ ν z, Bm (up h m k j y) h z → Bm (up h m k j y) h (z + unit _ ν) → P.ConeIso h m k U t j ν z) ∧
      ∀ x : Pts h, ConeIsoP U t j (ofs (up h m k j y) (offP h x))

/-- **`ConeIso` gives `ConeM` at the image** (`up_bondImg`, `boxBond_iso`, by induction). -/
theorem coneM_of_coneIso (hn : ∀ l, 4 * h + 2 ≤ nn h m k l) (J : ℕ) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (hJ : J ≤ k) (U : Config N (nn h m k 0)) :
    ∀ j ≤ J, ∀ κ y, P.ConeIso h m k U t j κ y →
      P.ConeM h m k U t j (P.bondImg (t j) (κ, y)).1 (P.bondImg (t j) (κ, y)).2 := by
  intro j
  induction j with
  | zero => intro _ _ _ _; trivial
  | succ j ih =>
    intro hj κ y hc
    obtain ⟨-, hl, hbox⟩ := hc
    have hup : up h m k j (P.bondImg (t (j + 1)) (κ, y)).2 = P.cImg (t j) (up h m k j y) κ h := by
      rw [P.up_bondImg h m k j (by omega), ht j (by omega)]
    have h1 : (P.bondImg (t (j + 1)) (κ, y)).1 = P.σ κ := by unfold bondImg; split_ifs <;> rfl
    refine ⟨fun _ x Γ Γ' => ?_, fun ν z hb => ?_⟩
    · rw [hup, h1]
      exact (hl x Γ Γ').le
    · rw [hup, h1] at hb
      obtain ⟨b, hbb, hbi⟩ := P.image_boxBond h (hn j) (t j) (up h m k j y) κ hb
      have := ih (by omega) b.1 b.2 (hbox b.1 b.2 hbb)
      rw [Prod.mk.eta, hbi] at this
      exact this

/-- **`ConeIso` gives `ConeQ` at the image** (`preB_bondImg`, `coneM_of_coneIso`, by induction). -/
theorem coneQ_of_coneIso (hn : ∀ l, 4 * h + 2 ≤ nn h m k l) (J : ℕ) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (hJ : J ≤ k) (U : Config N (nn h m k 0)) :
    ∀ j ≤ J, ∀ κ y, P.ConeIso h m k U t j κ y →
      P.ConeQ h m k U t j (P.bondImg (t j) (κ, y)).1 (P.bondImg (t j) (κ, y)).2 := by
  intro j
  induction j with
  | zero => intro _ _ _ _; trivial
  | succ j ih =>
    intro hj κ y hc
    obtain ⟨hb, -, hbox⟩ := hc
    have hup : up h m k j (P.bondImg (t (j + 1)) (κ, y)).2 = P.cImg (t j) (up h m k j y) κ h := by
      rw [P.up_bondImg h m k j (by omega), ht j (by omega)]
    have h1 : (P.bondImg (t (j + 1)) (κ, y)).1 = P.σ κ := by unfold bondImg; split_ifs <;> rfl
    refine ⟨?_, fun ν z hbb => ?_, fun ν z hbb => ?_⟩
    · rw [h1, Equiv.symm_apply_apply, P.preB_bondImg]
      exact hb
    · rw [hup, h1] at hbb
      obtain ⟨b, hbb', hbi⟩ := P.image_boxBond h (hn j) (t j) (up h m k j y) κ hbb
      have := P.coneM_of_coneIso h m k hn J t ht hJ U j (by omega) b.1 b.2 (hbox b.1 b.2 hbb')
      rw [Prod.mk.eta, hbi] at this
      exact this
    · rw [hup, h1] at hbb
      obtain ⟨b, hbb', hbi⟩ := P.image_boxBond h (hn j) (t j) (up h m k j y) κ hbb
      have := ih (by omega) b.1 b.2 (hbox b.1 b.2 hbb')
      rw [Prod.mk.eta, hbi] at this
      exact this

/-- **`ConeIsoP` gives `ConeQp` at the image** (`bm_iso`, `bondImg_ends`, the points of the block permuted). -/
theorem coneQp_of_coneIsoP (hn : ∀ l, 4 * h + 2 ≤ nn h m k l) (J : ℕ) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (hJ : J ≤ k) (U : Config N (nn h m k 0)) :
    ∀ j ≤ J, ∀ y, P.ConeIsoP h m k U t j y → P.ConeQp h m k U t j (P.apply y + t j) := by
  intro j
  induction j with
  | zero => intro _ _ _; trivial
  | succ j ih =>
    intro hj y hc
    obtain ⟨hg, hblk, hrec⟩ := hc
    have hpre : P.inv (P.apply y + t (j + 1) - t (j + 1)) = y := by rw [add_sub_cancel_right, inv_apply']
    have hup : up h m k j (P.apply y + t (j + 1)) = P.apply (up h m k j y) + t j := by
      rw [P.up_iso' h m k j (by omega), ht j (by omega)]
    refine ⟨by rw [hpre]; exact hg, fun ν z h1 h2 => ?_, fun x => ?_⟩
    · rw [hup] at h1 h2
      obtain ⟨b, hbi⟩ : ∃ b, P.bondImg (t j) b = (ν, z) :=
        ⟨(P.bondEquiv (t j)).symm (ν, z), (P.bondEquiv (t j)).apply_symm_apply _⟩
      have hz : z = (P.bondImg (t j) b).2 := by rw [hbi]
      have hν : ν = (P.bondImg (t j) b).1 := by rw [hbi]
      rw [hz, hν] at h2
      rw [hz] at h1
      have hb : Bm (up h m k j y) h b.2 ∧ Bm (up h m k j y) h (b.2 + unit _ b.1) := by
        rcases P.bondImg_ends (t j) b with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1] at h1
          rw [e2] at h2
          exact ⟨(P.bm_iso h (hn j) _ _ _).1 h1, (P.bm_iso h (hn j) _ _ _).1 h2⟩
        · rw [e1] at h1
          rw [e2] at h2
          exact ⟨(P.bm_iso h (hn j) _ _ _).1 h2, (P.bm_iso h (hn j) _ _ _).1 h1⟩
      have := P.coneM_of_coneIso h m k hn J t ht hJ U j (by omega) b.1 b.2 (hblk b.1 b.2 hb.1 hb.2)
      rw [Prod.mk.eta, hbi] at this
      exact this
    · have hx : x = P.ptsP (P.ptsInv x) := ((P.ptsEquiv h).apply_symm_apply x).symm
      rw [hup, hx, P.offP_ptsP, ofs_add_right, ← P.apply_ofs]
      exact ih (by omega) _ (hrec _)

/-- **`ConeIso` depends only on the bonds of the level `0` of the cone** (`Mpow_local`, `bondIso_congr`). -/
theorem coneIso_local (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) (t : ∀ j, Site (nn h m k j)) {U V : Config N (nn h m k 0)} :
    ∀ j ρ y, SFLocality.ConeB h m k (fun i x => U i x = V i x) j ρ y →
      P.ConeIso h m k U t j ρ y → P.ConeIso h m k V t j ρ y := by
  intro j
  induction j with
  | zero => intros; trivial
  | succ l ih =>
    intro ρ y hLocal hc
    obtain ⟨hb, hl, hrec⟩ := hc
    have hn₂ : 4 * h + 2 ≤ nn h m k l := le_trans (by omega) (hn l)
    have hEq : ∀ ν x, BoxBond (up h m k l y) h ρ ν x →
        Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U l ν x =
          Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) V l ν x :=
      fun ν x hx => SFLocality.Mpow_local hn U V l ν x (hLocal ν x hx)
    obtain ⟨hb', hl'⟩ := P.bondIso_congr hn₂ (t l) (up h m k l y) ρ hEq hb hl
    exact ⟨hb', hl', fun ν x hx => ih ν x (hLocal ν x hx) (hrec ν x hx)⟩

/-- **`ConeIso` is invariant under unitary gauge transformations** (`Mpow_gauge`, `bondIso_gauge`). -/
theorem coneIso_gauge (t : ∀ j, Site (nn h m k j)) (U : Config N (nn h m k 0)) (u : Site (nn h m k 0) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∀ j ≤ k, ∀ ρ y, P.ConeIso h m k U t j ρ y → P.ConeIso h m k (U.gauge u) t j ρ y := by
  intro j
  induction j with
  | zero => intros; trivial
  | succ l ih =>
    intro hl ρ y hc
    obtain ⟨hb, hlw, hrec⟩ := hc
    have hu' : ∀ x, (((u ∘ SFCov.ups h m k l) x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => hu _
    obtain ⟨hb', hl'⟩ := P.bondIso_gauge (t l) _ ρ h _ (u ∘ SFCov.ups h m k l) hu' hb hlw
    refine ⟨?_, ?_, fun ν x hx => ih (by omega) ν x (hrec ν x hx)⟩
    · rw [SFCov.Mpow_gauge h m k U u l (by omega)]; exact hb'
    · rw [SFCov.Mpow_gauge h m k U u l (by omega)]; exact hl'

end Cone

/-! ### The hypotheses of the transports of the sequence from the cone conditions -/

section Seq

open MultiscaleAverages Lattices SequenceAverages RetainedGauge SequenceIndex

variable (P : SignedPerm)

/-- **`BseqIso` from `ConeIso` at the bonds of the layers**: the family of the bonds at which `ConeIso` holds is closed
by its recursion, `(1/i)log𝓜` is analytic there (`relLog_analyticAt`), and `ConeM` holds at the images of the bonds of
the boxes (`coneM_of_coneIso`). -/
def bseqIso_of_coneIso (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) (hn : ∀ l, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l)
    (hc : ∀ c : LBond S, P.ConeIso (hS S) S.mT S.k W (fun j => levelTrans S j t) c.1.1 c.1.2.2
      (crd S c.1.1 c.1.2.1)) : P.BseqIso S hd W where
  Fam l := {b | P.ConeIso (hS S) S.mT S.k W (fun j => levelTrans S j t) l b.1 b.2}
  closed := fun _ _ _ _ hy ρ z h1 h2 => hy.2.2 ρ z ⟨h1, h2⟩
  layers := fun c => hc c
  an := fun _ _ _ _ hz => relLog_analyticAt hz.1.good0 hz.1.good1 hz.1.loops
  bond := fun _ _ _ _ hz => hz.1
  coneM := fun l hl _ _ hz b hb => P.coneM_of_coneIso (hS S) S.mT S.k hn J (fun j => levelTrans S j t)
    (fun j hj => up_levelTrans S hj hd.le_k t hd.mem) hd.le_k W l hl.le b.1 b.2 (hz.2.2 b.1 b.2 hb)

/-- **`SeqIso` from `ConeIso` at the bonds of the layers and `ConeIsoP` at the points of `𝐁`**. -/
theorem seqIso_of_cones (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) (hn : ∀ l, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l)
    (hc : ∀ c : LBond S, P.ConeIso (hS S) S.mT S.k W (fun j => levelTrans S j t) c.1.1 c.1.2.2
      (crd S c.1.1 c.1.2.1))
    (hp : ∀ y : BPt S, P.ConeIsoP (hS S) S.mT S.k W (fun j => levelTrans S j t) y.1.1 (crd S y.1.1 y.1.2)) :
    P.SeqIso S hd W where
  dims := hn
  cone := fun c => P.coneQ_of_coneIso (hS S) S.mT S.k hn J (fun j => levelTrans S j t)
    (fun j hj => up_levelTrans S hj hd.le_k t hd.mem) hd.le_k W c.1.1 (hd.lev _ c.2) _ _ (hc c)
  coneP := fun y => P.coneQp_of_coneIsoP (hS S) S.mT S.k hn J (fun j => levelTrans S j t)
    (fun j hj => up_levelTrans S hj hd.le_k t hd.mem) hd.le_k W y.1.1 (hd.levB _ y.2) _ (hp y)

end Seq

end SignedPerm
end RetainedSmallField

/-! ### The cone condition of the isometry at a small field on the region of a bond -/

namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal
  MultiscaleAverages AverageHolo RelativeAverage LatticePaths RegularAverages BlockPaths AxialStraightLattice
  AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`ConeIso` at `e^{iX}` for `X` small on the region of a bond of the layers**: on the region of every level
`l < j`, `Mˡ(e^{iX}) = e^{iA'_l}` with `‖A'_l‖ ≤ K t L^{-(j-l)}` (`levels_expX_active`), and `bondIso_of_UX` gives the
conditions of the isometry at the bonds whose box lies in the region; the boxes of the bonds of the region lie in the
region of the level below (`rg_box`), by induction over the levels. -/
theorem coneIso_of_region (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      ∀ (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
        {j : ℕ} {y : Site (SequenceAverages.N0 S)} {κ : Fin 4}, (j, y, κ) ∈ QB S →
        ∀ {X : Form1 N (SequenceAverages.N0 S)} {t : ℝ}, 0 ≤ t → t ≤ c →
        (∀ ρ (x : Fin 4 → ℤ), Rg (SequenceAverages.hS S) j κ 0 x →
          Rg (SequenceAverages.hS S) j κ 0 (x + Lz (SequenceAverages.hS S) ^ 0 • Pi.single ρ 1) →
            ‖X ρ (y + fun σ => (x σ : ZMod (SequenceAverages.N0 S)))‖ ≤ t * ((S.L : ℝ) ^ j)⁻¹) →
        ∀ (P : RetainedSmallField.SignedPerm) (tr : ∀ l, Site (nn (SequenceAverages.hS S) S.mT S.k l)),
          P.ConeIso (SequenceAverages.hS S) S.mT S.k (cfgX X) tr j κ (SequenceAverages.crd S j (S.ef y)) := by
  classical
  obtain ⟨c1, Ko, hc1, hKo, hlev⟩ := LevelsBridge.levels_expX_active h₀ G hGc hN hh₀
  obtain ⟨ci, hci, hbi⟩ := RetainedSmallField.SignedPerm.bondIso_of_UX (N := N) h₀
  refine ⟨min c1 (ci / (2 * (Ko + 1))), lt_min hc1 (by positivity), ?_⟩
  intro S hSL
  subst hSL
  set h := SequenceAverages.hS S with hhd
  intro hn j yf κ0 hq X t' ht0 htc hX P tr
  have hq' := hq
  simp only [QB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and] at hq'
  obtain ⟨hjk', hlat, -⟩ := hq'
  have hjk : j ≤ S.k := by omega
  rw [crd_ef S hjk hlat]
  set c0 := c0Of S hlat
  set base : ∀ l, Site (nn h S.mT S.k l) := LevelsBridge.baseOf h S.mT S.k c0 j
  have ht1 : t' ≤ c1 := htc.trans (min_le_left _ _)
  have hKt : Ko * t' < ci := by
    have h2 : t' ≤ ci / (2 * (Ko + 1)) := htc.trans (min_le_right _ _)
    have h3 : (Ko + 1) * t' ≤ ci / 2 := by
      have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ Ko + 1)
      rwa [show (Ko + 1) * (ci / (2 * (Ko + 1))) = ci / 2 by field_simp] at this
    nlinarith
  have hLr : (((2 * h + 1 : ℕ)) : ℝ) = S.L := Lr_hS S
  have hXb : ∀ ρ x, BoxGeometry.Lat (Lz h) 0 x → Rg h j κ0 0 x → Rg h j κ0 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
      ‖X ρ (img h (base 0) 0 x)‖ ≤ t' * ((((2 * h + 1 : ℕ)) : ℝ) ^ j)⁻¹ := by
    intro ρ x _ h1 h2
    rw [show base 0 = yf from baseOf_zero S hlat, img_zero, hLr]
    exact hX ρ x h1 h2
  have hlev' := hlev S.mT S.k j κ0 hjk (fun l _ => hn l) c0 X t' hXb ht0 ht1
  have hcfg : cfgX X = moveC oneC X := by
    funext ρ z; simp [cfgX, AverageHolo.moveC, RelativeAverage.oneC]
  -- the field `A'` of the level `l` and the agreement on the region
  have hlevel : ∀ l, l < j → ∃ A' : Fin 4 → Site (nn h S.mT S.k l) → Mat, ‖A'‖ < ci ∧
      ∀ ν x, BoxGeometry.Lat (Lz h) l x → Rg h j κ0 l x → Rg h j κ0 l (x + Lz h ^ l • Pi.single ν 1) →
        Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) l ν (img h (base l) l x) =
          UX A' ν (img h (base l) l x) := by
    intro l hl
    set Pr : Fin 4 → Site (nn h S.mT S.k l) → Prop := fun ν z => ∃ x, BoxGeometry.Lat (Lz h) l x ∧
      Rg h j κ0 l x ∧ Rg h j κ0 l (x + Lz h ^ l • Pi.single ν 1) ∧ z = img h (base l) l x
    have hex : ∀ ν z, Pr ν z → ∃ A : Mat,
        Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) l ν z = expU (Complex.I • A) ∧
          ‖A‖ ≤ Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ := by
      rintro ν z ⟨x, hx, h1, h2, rfl⟩
      obtain ⟨A, hA, hAn⟩ := hlev' l hl.le ν x hx h1 h2
      exact ⟨A, by rw [hcfg]; exact hA, hAn⟩
    have hq1 : ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by push_cast; linarith))
    have hbd : Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ Ko * t' :=
      mul_le_of_le_one_right (by positivity) hq1
    refine ⟨fun ν z => if hz : Pr ν z then (hex ν z hz).choose else 0, ?_, fun ν x hx h1 h2 => ?_⟩
    · refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z => ?_) hKt
      split_ifs with hz
      · exact (hex ν z hz).choose_spec.2.trans hbd
      · simp only [norm_zero]; positivity
    · have hz : Pr ν (img h (base l) l x) := ⟨x, hx, h1, h2, rfl⟩
      have hc := (hex ν _ hz).choose_spec.1
      simp only [UX, moveC, dif_pos hz, RelativeAverage.oneC, mul_one]
      exact hc
  -- the sites of a box as images of the region
  have himg : ∀ l x' (w : Site (nn h S.mT S.k l)), BoxGeometry.Lat (Lz h) l x' →
      w = img h (base l) l (x' + Lz h ^ l • rep (img h (base l) l x') h w) := fun l x' w hx' => by
    rw [← img_add (base l) hx', StraightExtension.ofs_rep]
  have hlatv : ∀ l x' (v : Fin 4 → ℤ), BoxGeometry.Lat (Lz h) l x' →
      BoxGeometry.Lat (Lz h) l (x' + Lz h ^ l • v) := fun l x' v hx' σ => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (hx' σ).add (dvd_mul_right _ _)
  have hsucc : ∀ l, l < S.k → ∀ x' (w : Site (nn h S.mT S.k l)) (κ ν : Fin 4),
      (Bm (img h (base l) l x') h w ∨ Bp (img h (base l) l x') h κ w) →
      x' + Lz h ^ l • rep (img h (base l) l x') h w + Lz h ^ l • Pi.single ν 1 =
        x' + Lz h ^ l • rep (img h (base l) l x') h (w + unit _ ν) := fun l hlk x' w κ ν hw => by
    rw [StraightExtension.rep_succ (hn l) hw ν, smul_add, add_assoc]
  -- the induction over the levels
  have key : ∀ l, l ≤ j → ∀ κ x', BoxGeometry.Lat (Lz h) l x' → Rg h j κ0 l x' →
      Rg h j κ0 l (x' + Lz h ^ l • Pi.single κ 1) →
      P.ConeIso h S.mT S.k (cfgX X) tr l κ (img h (base l) l x') := by
    intro l
    induction l with
    | zero => intro _ _ _ _ _ _; trivial
    | succ l ih =>
        intro hl κ x' hx' h1 h2
        have hlk : l < S.k := lt_of_lt_of_le (by omega) hjk
        have hup := LevelsBridge.up_img h S.mT S.k base l hlk
          (LevelsBridge.base_up h S.mT S.k c0 j l (by omega) hlk) x' hx'
        have hx'l : BoxGeometry.Lat (Lz h) l x' := fun σ =>
          (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hx' σ)
        obtain ⟨A', hA's, hA'eq⟩ := hlevel l (by omega)
        have h42 : 4 * h + 2 ≤ nn h S.mT S.k l := le_trans (by omega : 4 * h + 2 ≤ 4 * h + 4) (hn l)
        have hbox : ∀ ν z, BoxBond (img h (base l) l x') h κ ν z →
            Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) l ν z = UX A' ν z := by
          intro ν z hz
          rw [himg l x' z hx'l]
          refine hA'eq ν _ (hlatv l x' _ hx'l) (rg_box h1 h2 hz.1) ?_
          rw [hsucc l (by omega) x' z κ ν hz.1]
          exact rg_box h1 h2 hz.2
        obtain ⟨hB, hL⟩ := hbi P h42 (tr l) (img h (base l) l x') κ _ A' hA's hbox
        refine ⟨?_, ?_, fun ρ z hb => ?_⟩
        · rw [hup]; exact hB
        · rw [hup]; exact hL
        · rw [hup] at hb
          rw [himg l x' z hx'l]
          refine ih (by omega) ρ _ (hlatv l x' _ hx'l) (rg_box h1 h2 hb.1) ?_
          rw [hsucc l (by omega) x' z κ ρ hb.1]
          exact rg_box h1 h2 hb.2
  have h0 := key j le_rfl κ0 0 (fun σ => dvd_zero _) (fun σ => by
      have : (0 : ℤ) ≤ if σ = κ0 ∨ σ = κ0 then Lz h ^ j else 0 := by
        split_ifs <;> [exact pow_nonneg (by unfold Lz; omega) _; exact le_rfl]
      simp only [Hw, sub_self, Int.zero_ediv, neg_zero, Pi.zero_apply]; exact ⟨le_rfl, by linarith⟩)
    (fun σ => by
      simp only [Hw, sub_self, Int.zero_ediv, neg_zero, add_zero, zero_add, Pi.smul_apply, smul_eq_mul]
      by_cases hσ : σ = κ0
      · subst hσ; simp; exact pow_nonneg (by unfold Lz; omega) _
      · simp [Pi.single_apply, hσ])
  have hi0 : img h (base j) j 0 = base j := by
    funext σ; simp [img, qt, ofs]
  rw [hi0] at h0
  exact h0

end SFBounds

/-! ### The cone conditions of the isometry on an averaging region -/

namespace SFAnalytic

open Lattices MultiscaleAverages RelativeAverage BoxGeometry LatticePaths BlockPaths AxialStraightLattice
  AxialReference AverageHolo RegularAverages

variable {N h m k : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The conditions of the isometry at the boxes of the bonds of an averaging region**. -/
def AveragingBoxesIso (P : RetainedSmallField.SignedPerm) (t : ∀ l, Site (nn h m k l)) (base : ∀ l, Site (nn h m k l))
    (j : ℕ) (μ : Fin 4) (V : ∀ l, Config N (nn h m k l)) : Prop :=
  ∀ l < j, ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h j μ (l + 1) x →
    Rg h j μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
    P.BondIso (t l) (V l) (img h (base l) l x) ρ h ∧
      LoopsWithin (P.config (t l) (V l)) (P.cImg (t l) (img h (base l) l x) ρ h) (P.σ ρ) h (1 / 4)

/-- **The conditions of the isometry on a region from perturbed reference fields** (the argument of
`averagingBoxesGood_of_perturbed_levels`, with `bondIso_of_core`). -/
theorem averagingBoxesIso_of_perturbed_levels (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (P : RetainedSmallField.SignedPerm) {m k : ℕ} (hn : ∀ l, 4 * h + 4 ≤ nn h m k l)
        (t base : ∀ l, Site (nn h m k l)) (j : ℕ) (μ : Fin 4)
        (U V : ∀ l, Config N (nn h m k l))
        (A : ∀ l, Fin 4 → Site (nn h m k l) → Mat) (a₀ a₁ : ℕ → ℝ),
      (∀ l, (U l).IsGaugeField) →
      (∀ l < j, 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l ≤ c ∧ a₁ l ≤ c) →
      (∀ l < j, ∀ ν x, Lat (Lz h) l x → Rg h j μ l x →
         Rg h j μ l (x + Lz h ^ l • Pi.single ν 1) →
         V l ν (img h (base l) l x) = moveC (U l) (A l) ν (img h (base l) l x)) →
      (∀ l < j, ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h j μ (l + 1) x →
        Rg h j μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ ν κ z, LatticePaths.PlaqIn (LatticePaths.boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) ν κ z →
          hs ((plaq (U l) ν κ z : Mat) - 1) ≤ a₀ l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A l ν z‖ ≤ a₁ l)) →
      AveragingBoxesIso P t base j μ V := by
  obtain ⟨c, hc, hcore⟩ := RetainedSmallField.SignedPerm.bondIso_of_core (N := N) h
  refine ⟨c, hc, ?_⟩
  intro P m k hn t base j μ U V A a₀ a₁ hU ha hUV hBox l hl ρ x hx h0 h1
  obtain ⟨hpl, hAnorm⟩ := hBox l hl ρ x hx h0 h1
  obtain ⟨ha₀, ha₁, ha₀c, ha₁c⟩ := ha l hl
  obtain ⟨hb, hlw⟩ := hcore P (U l) (hU l) (hn l) (t l) (img h (base l) l x) ρ (a₀ l) (a₁ l) ha₀ ha₁ ha₀c ha₁c
    hpl (A l) hAnorm
  have hn₂ : 4 * h + 2 ≤ nn h m k l := le_trans (by omega) (hn l)
  have hAgree : ∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → moveC (U l) (A l) ν z = V l ν z := by
    intro ν z hz
    obtain ⟨w, hw, hw₀, hw₁, rfl⟩ := box_site (hn l) (base l) hx h0 h1 hz
    exact (hUV l hl ν w hw hw₀ hw₁).symm
  exact P.bondIso_congr hn₂ (t l) _ ρ hAgree hb hlw

/-- **`ConeIso` on the bonds of an averaging region** (as `QGood1_of_averagingBoxesGood`). -/
theorem coneIso_of_averagingBoxesIso (P : RetainedSmallField.SignedPerm) {j : ℕ} {μ : Fin 4} (hj : j ≤ k)
    (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) (t base : ∀ l, Site (nn h m k l))
    (hbase : ∀ l < j, up h m k l (base (l + 1)) = base l) (U : Config N (nn h m k 0))
    (hBoxes : AveragingBoxesIso P t base j μ (fun l => Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U l)) :
    ∀ l ≤ j, ∀ ρ x, Lat (Lz h) l x → Rg h j μ l x → Rg h j μ l (x + Lz h ^ l • Pi.single ρ 1) →
      P.ConeIso h m k U t l ρ (img h (base l) l x) := by
  intro l
  induction l with
  | zero => intros; trivial
  | succ l ih =>
      intro hl ρ x hx h0 h1
      have hlt : l < j := by omega
      have hup := LevelsBridge.up_img h m k base l (hlt.trans_le hj) (hbase l hlt) x hx
      obtain ⟨hb, hlw⟩ := hBoxes l hlt ρ x hx h0 h1
      refine ⟨by rw [hup]; exact hb, by rw [hup]; exact hlw, fun ν z hz => ?_⟩
      rw [hup] at hz
      obtain ⟨x', hx', hx₀, hx₁, rfl⟩ := box_site (hn l) (base l) hx h0 h1 hz
      exact ih hlt.le ν x' hx' hx₀ hx₁

/-- **`ConeIsoP` on the points of an averaging region**: the goodness at a point and at its image from a bond of the
region with an end at it (`rg_end_img`), `ConeIso` at the bonds of its block (bonds of the region of the level below,
`rg_bm`), and the points of the block (`rg_site`), by induction. -/
theorem coneIsoP_of_averagingBoxesIso (P : RetainedSmallField.SignedPerm) {j : ℕ} {μ : Fin 4} (hj : j ≤ k)
    (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) (t base : ∀ l, Site (nn h m k l))
    (hbase : ∀ l < j, up h m k l (base (l + 1)) = base l) (U : Config N (nn h m k 0))
    (hBoxes : AveragingBoxesIso P t base j μ (fun l => Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U l)) :
    ∀ l ≤ j, ∀ y, Lat (Lz h) l y → Rg h j μ l y → P.ConeIsoP h m k U t l (img h (base l) l y) := by
  intro l
  induction l with
  | zero => intros; trivial
  | succ l ih =>
      intro hl y hy hR
      have hlt : l < j := by omega
      have hup := LevelsBridge.up_img h m k base l (hlt.trans_le hj) (hbase l hlt) y hy
      have hyl := CoreLean.AxialStraightLattice.lat_le hy
      have hGood : GoodAt (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U l) (img h (base l) l y) h ∧
          GoodAt (P.config (t l) (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U l))
            (P.apply (img h (base l) l y) + t l) h := by
        obtain ⟨x, b, hx, hx₀, hx₁, hEnd⟩ := rg_end_img (base l) hl hy hR
        rw [hEnd]
        obtain ⟨hB, -⟩ := hBoxes l hlt μ x hx hx₀ hx₁
        cases b
        · simp only [endW, Bool.false_eq_true, ite_false, ofs_zero]
          exact ⟨hB.good0, hB.good0'⟩
        · exact ⟨hB.good1, hB.good1'⟩
      refine ⟨by rw [hup]; exact hGood, fun ν z h1 h2 => ?_, fun p => ?_⟩
      · rw [hup] at h1 h2
        have hz : z = img h (base l) l (y + Lz h ^ l • rep (img h (base l) l y) h z) := by
          rw [← img_add (base l) hyl, StraightExtension.ofs_rep]
        have hz' : y + Lz h ^ l • rep (img h (base l) l y) h z + Lz h ^ l • Pi.single ν 1 =
            y + Lz h ^ l • rep (img h (base l) l y) h (z + unit _ ν) := by
          rw [StraightExtension.rep_succ (hn l) (μ := 0) (Or.inl h1) ν, smul_add, add_assoc]
        rw [hz]
        refine coneIso_of_averagingBoxesIso P hj hn t base hbase U hBoxes l hlt.le ν _ (lat_add_smul hyl _)
          (SFBounds.rg_bm hR h1) ?_
        rw [hz']
        exact SFBounds.rg_bm hR h2
      · rw [hup, img_add (base l) hyl]
        exact ih hlt.le _ (lat_add_smul hyl _) (rg_site hR p)

end SFAnalytic

namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing LatticeKappa WalkLocal
  AverageHolo AxialReference BlockHolonomies LatticePaths SequenceOperators

variable {N : ℕ}

/-- **`ConeIsoP` at a point of the averaging region of `𝐁` under wide-domain regularity**: the regional level data
with the radius of the polydisc of the isometry (`dirichlet_regional_average_levels`), the conditions at the boxes
(`averagingBoxesIso_of_perturbed_levels`), and `coneIsoP_of_averagingBoxesIso` at the top level (the argument of
`Wlev_bounds_and_boxes_good_dirichlet` and `Wf_analyticAt_and_good_of_wide_regular`). -/
theorem coneIsoP_regional (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      G.carrier ≤ G.complexified →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        (S.toDomSeq).RegWide G S.mM U0 α₀ (dirichletRegularSites S ΩD) →
      (∀ μ x, U0 μ x ∈ G.carrier) → (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c →
      ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ μ x, A'' μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
      (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
        S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
      α₁ * S.L < c → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → U μ x = AverageHolo.moveC U0 A'' μ x) →
      ∀ (j : ℕ) (y : Site (SequenceAverages.N0 S)) (hlat : InLat S.L j y), j ≤ S.k → y ∈ (S.toDomSeq).Ω j →
      ∀ (P : RetainedSmallField.SignedPerm)
        (tr : ∀ l, Site (MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)),
        P.ConeIsoP (SequenceAverages.hS S) S.mT S.k U tr j (SequenceAverages.crd S j (S.ef y)) := by
  obtain ⟨ci, hci, hIso⟩ := SFAnalytic.averagingBoxesIso_of_perturbed_levels (N := N) h₀
  obtain ⟨c, hc, h⟩ := dirichlet_regional_average_levels h₀ hh₀ G hGc hN (ε := ci) hci
  refine ⟨c, hc, ?_⟩
  intro S hSL hRM hn hGG ΩD hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc U hU j y hlat hjk hyΩ P tr
  subst hSL
  have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hM : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
    nlinarith
  have hRegion (hj : 0 < j) (z : Fin 4 → ℤ)
      (hz : RelativeAverage.Rg (SequenceAverages.hS S) j 0 0 z) :
      let p := y + fun σ => (z σ : ZMod (SequenceAverages.N0 S))
      p ∈ (S.toDomSeq).Ω (j - 1) ∧ S.ef p ∈ ΩD := by
    intro p
    have h1 := region_scale_gen hRM₂ hyΩ z hz
    change j ≤ S.toDomSeq.sc p + 1 at h1
    exact ⟨S.toDomSeq.Ω_anti (by omega) (S.toDomSeq.mem_sc p),
      positive_average_region_retained hwide hRM₂ hj hyΩ z hz⟩
  obtain ⟨-, -, ⟨d⟩⟩ := h S rfl hRM hn hGG hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc
    U hU j y hlat hjk 0 hRegion
  have hBox : SFAnalytic.AveragingBoxesIso P tr
      (LevelsBridge.baseOf (SequenceAverages.hS S) S.mT S.k (c0Of S hlat) j) j 0
      (fun l => MultiscaleAverages.Mpow (SequenceAverages.hS S) S.mT S.k
        (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U l) :=
    hIso P hn tr _ j 0 d.reference _ d.relative d.curvature d.size d.isGaugeField
      (fun l hl => by
        obtain ⟨h1, h2, h3⟩ := d.small l hl
        have hq : ((((2 * SequenceAverages.hS S + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ (by push_cast; linarith))
        have : d.curvature l + d.size l ≤ ci := h3.trans (mul_le_of_le_one_right hci.le hq)
        exact ⟨h1, h2, by linarith, by linarith⟩)
      (fun l hl ν x hx h0 h1 => d.agrees l hl ν x ⟨hx, h0, h1⟩)
      (fun l hl ρ x hx h0 h1 => d.boxBounds l hl ρ x ⟨hx, h0, h1⟩)
  have hup (l : ℕ) (hl : l < j) : MultiscaleAverages.up (SequenceAverages.hS S) S.mT S.k l
      (LevelsBridge.baseOf (SequenceAverages.hS S) S.mT S.k (c0Of S hlat) j (l + 1)) =
        LevelsBridge.baseOf (SequenceAverages.hS S) S.mT S.k (c0Of S hlat) j l :=
    LevelsBridge.base_up (SequenceAverages.hS S) S.mT S.k (c0Of S hlat) j l hl (hl.trans_le hjk)
  have hBaseZero : AxialStraightLattice.img (SequenceAverages.hS S)
      (LevelsBridge.baseOf (SequenceAverages.hS S) S.mT S.k (c0Of S hlat) j j) j 0 =
        LevelsBridge.baseOf (SequenceAverages.hS S) S.mT S.k (c0Of S hlat) j j := by
    have hz : AxialStraightLattice.qt (SequenceAverages.hS S) j 0 = 0 := AxialStraightLattice.qt_eq (by simp)
    rw [AxialStraightLattice.img, hz, LatticePaths.ofs_zero]
  rw [crd_ef S hjk hlat]
  have h0 := SFAnalytic.coneIsoP_of_averagingBoxesIso P hjk hn tr _ hup U hBox j le_rfl 0
    (fun _ => dvd_zero _) (RB_top S j 0).2.1
  rwa [hBaseZero] at h0

end SFBounds

namespace BlockFormDirichlet.LayerBump

open Lattices SequenceAverages SequenceIndex SFBounds MultiscaleAverages

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`ConeIso` at a bond of the layers from small logarithms in a fixed gauge on its box**: the links of the box are
those of `e^{iX}` for a field `X` small on the region (`exists_config_log_of_box`), `ConeIso` holds there
(`coneIso_of_region`), depends only on the box (`coneB_Xc`, `coneIso_local`), and the gauge is undone
(`coneIso_gauge`). -/
theorem coneIso_of_box_logs (G : GaugeGroup N) (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (b : LBond S)
      (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → Matˣ), (∀ x, u x ∈ G.carrier) →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧ ‖X‖ < δ * ((S.L : ℝ) ^ b.scale)⁻¹) →
      ∀ (P : RetainedSmallField.SignedPerm) (tr : ∀ l, Site (nn (hS S) S.mT S.k l)),
        P.ConeIso (hS S) S.mT S.k U tr b.scale b.1.2.2 (crd S b.scale b.1.2.1) := by
  classical
  obtain ⟨c, hc, hGood⟩ := SFBounds.coneIso_of_region ((L - 1) / 2) (by omega) G hGc (NeZero.pos N)
  refine ⟨c, hc, ?_⟩
  intro S hSL hn b U u hu hlog P tr
  obtain ⟨X, hX, -, hXnorm⟩ := exists_config_log_of_box S (rowIndex_mem S b) (U.gauge u) (ε := c) fun e he => by
    obtain ⟨Y, hY, hnY⟩ := hlog e he
    exact ⟨Y, hY, hnY.le⟩
  have hCone := hGood S (by simp [hS, hSL]) hn (rowIndex_mem S b) hc.le le_rfl hXnorm P tr
  rw [ef_initialFine S b] at hCone
  have hLocal := coneB_Xc S hn (P := fun i x => SFBox.cfgX X i x = (U.gauge u) i x) (rowIndex_mem S b)
    fun i x hx hx' => by
      have he : (x, i) ∈ Bq S b.scale (initialFine S b) b.1.2.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hx'⟩
      exact (hX (x, i) he).1.symm
  rw [ef_initialFine S b] at hLocal
  have hGauged := P.coneIso_local (hS S) S.mT S.k hn tr _ _ _ hLocal hCone
  have hOriginal : (U.gauge u).gauge (fun x => (u x)⁻¹) = U := by
    funext i x
    simp only [Config.gauge, inv_inv]
    group
  have hUngauged := P.coneIso_gauge (hS S) S.mT S.k tr (U.gauge u) (fun x => (u x)⁻¹)
    (fun x => G.unitary _ (G.carrier.inv_mem (hu x))) b.scale b.property.1 _ _ hGauged
  rw [hOriginal] at hUngauged
  exact hUngauged

open SeqDom SFBox WalkLocal BlockHolonomies UnitLocalField in
/-- **`ConeIso` at the bonds of the layers under wide-field regularity**: the gauge with small logarithms on the row
box (`rowBox_gauge_logs_on_box`, from the scaled plaquettes `wide_scaled_plaquettes`) and the relative field on the
collar combine (`psi`) to small logarithms of the moved configuration on the box of each bond of the layers
(the argument of `Qseq_analyticAt_and_good_of_wide_regular`), and `coneIso_of_box_logs` applies. -/
theorem coneIso_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L →
      21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))},
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α₁ : ℝ), 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      ∀ (b : LBond S) (P : RetainedSmallField.SignedPerm) (tr : ∀ l, Site (nn (hS S) S.mT S.k l)),
        P.ConeIso (hS S) S.mT S.k (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)) tr b.scale b.1.2.2
          (crd S b.scale b.1.2.1) := by
  classical
  obtain ⟨δ, hδ, hChart⟩ := coneIso_of_box_logs G hGc L hL
  let d := min (1 / 256) (δ / 4)
  let C : ℝ := L + 19 * Real.sqrt N * (L : ℝ) ^ 2 * (30 * (L : ℝ) ^ 3)
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  refine ⟨min (1 / (320 * (L : ℝ))) (d / C), lt_min (by positivity) (div_pos hd hC), ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg A α₁ hα₁ hA hSmall b P tr
  let D := S.ef ⁻¹' ΩD
  let ε := 30 * (S.L : ℝ) ^ 3 * (S.L : ℝ) ^ S.mM * α₀
  let k := 19 * Real.sqrt N * (S.L : ℝ) ^ 2
  have hSLp : (0 : ℝ) < S.L := Nat.cast_pos.mpr S.Lpos
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hSize₀ : (S.L : ℝ) ^ S.mM * α₀ ≤ 1 / (320 * (S.L : ℝ)) := by
    rw [hSL] at hSmall ⊢
    exact (le_add_of_nonneg_right hα₁).trans (hSmall.trans (min_le_left _ _))
  have h320 : 320 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM * α₀ ≤ 1 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : 0 < (320 : ℝ)) hSLp)).mp hSize₀
    linarith only [h, show 320 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM * α₀ =
      ((S.L : ℝ) ^ S.mM * α₀) * (320 * (S.L : ℝ)) by ring]
  have hSize : (S.L : ℝ) * α₁ + k * ε ≤ d := by
    have hb := (le_div_iff₀ hC).mp (hSmall.trans (min_le_right _ _))
    have he : ((S.L : ℝ) ^ S.mM * α₀ + α₁) * C =
        (S.L : ℝ) * α₁ + k * ε + (S.L : ℝ) * ((S.L : ℝ) ^ S.mM * α₀) +
          k * (30 * (S.L : ℝ) ^ 3) * α₁ := by
      dsimp only [C, k, ε]
      rw [hSL]
      ring
    rw [he] at hb
    linarith only [hb, show 0 ≤ (S.L : ℝ) * ((S.L : ℝ) ^ S.mM * α₀) by positivity,
      show 0 ≤ k * (30 * (S.L : ℝ) ^ 3) * α₁ by dsimp only [k]; positivity]
  have hkε : k * ε ≤ d := by linarith only [hSize, mul_nonneg hSLp.le hα₁]
  have hd₁ : d ≤ 1 / 256 := min_le_left _ _
  have hdδ : d ≤ δ / 4 := min_le_right _ _
  have hsmall : 12 * Real.sqrt N * (S.L : ℝ) ^ 2 * ε ≤ 1 / 4 := by
    have hle : 12 * Real.sqrt N * (S.L : ℝ) ^ 2 * ε ≤ k * ε := by
      dsimp only [k]; gcongr; norm_num
    linarith only [hle, hkε, hd₁]
  have hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (S.L ^ S.mM) hR
  have hRM₄ : 4 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 4 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hPlaq := wide_scaled_plaquettes hWide hRM hα₀ h320 hReg
  by_cases hb : b.scale = 0
  · have hzero (n : ℕ) (hn₀ : n = 0) (z : Site (nn (hS S) S.mT S.k n)) (κ : Fin 4) :
        P.ConeIso (hS S) S.mT S.k (AverageHolo.moveC U (truncD S D A)) tr n κ z := by
      subst n
      trivial
    exact hzero _ hb _ _
  have hbpos := Nat.pos_of_ne_zero hb
  have hBox (x : Site (SequenceAverages.N0 S)) (hx : x ∈ rowBox S b) :
      x ∈ (S.toDomSeq).Ω (b.scale - 1) ∩ D :=
    ⟨rowBox_mem_prev S hRM₄ b hx, rowBox_subset_wide hWide hRM₄ b hbpos hx⟩
  obtain ⟨u, hu, hLogs⟩ := rowBox_gauge_logs_on_box S U hU hε hsmall b hbpos fun i j x hx =>
    hPlaq _ ((Nat.sub_le _ _).trans b.property.1) i j x
      ⟨hBox _ hx.1, hBox _ hx.2.1, hBox _ hx.2.2.1, hBox _ hx.2.2.2⟩
  refine hChart S hSL hn b _ u hu ?_ P tr
  intro e he
  obtain ⟨_, hx, hx'⟩ := Finset.mem_filter.mp he
  have hRow := Xc_subset_rowBox S b hx
  have hRow' := Xc_subset_rowBox S b hx'
  have hNear := mem_nearD_of_mem (hBox _ hRow).2
  obtain ⟨Z, hZ, hZn⟩ := hLogs ⟨e.1, e.2, true⟩ hRow hRow'
  change (U.gauge u) e.2 e.1 = expU (Complex.I • Z) at hZ
  let Y := Ad (u e.1) (A e.2 e.1)
  have hYeq : ‖Y‖ = ‖A e.2 e.1‖ := SupportCont.opNorm_Ad_unitary (G.unitary _ (hu e.1)) _
  have hYprev := hA.value (b.scale - 1) e.2 e.1 hNear
    (S.mem_toDomSeq_Ω.mp (hBox _ hRow).1) (S.mem_toDomSeq_Ω.mp (hBox _ hRow').1)
  have hr : 0 < (S.L : ℝ) ^ b.scale := pow_pos hSLp _
  have hYn : ‖Y‖ ≤ ((S.L : ℝ) * α₁) * ((S.L : ℝ) ^ b.scale)⁻¹ := by
    rw [hYeq, ← div_eq_mul_inv, le_div_iff₀ hr]
    have hpow : (S.L : ℝ) ^ b.scale = (S.L : ℝ) * (S.L : ℝ) ^ (b.scale - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hbpos]
    rw [hpow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using hYprev) hSLp.le
  have hSum : ‖Y‖ + ‖Z‖ ≤ d * ((S.L : ℝ) ^ b.scale)⁻¹ := by
    refine (add_le_add hYn hZn).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hSize (inv_nonneg.mpr hr.le)
  have hPow : ((S.L : ℝ) ^ b.scale)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ S.L by omega)))
  have hTotal : ‖Y‖ + ‖Z‖ ≤ 1 / 256 :=
    (hSum.trans (mul_le_of_le_one_right hd.le hPow)).trans hd₁
  have hpsi := psi_norm_le (Y := Y) (Y' := Z)
    (by linarith only [hTotal, norm_nonneg Z]) (by linarith only [hTotal, norm_nonneg Y])
    (by linarith only [hTotal, norm_nonneg Z])
  refine ⟨psi Y Z, ?_, ?_⟩
  · have hBCH : ‖Y‖ + ‖Z‖ < Real.log 2 := by linarith only [hTotal, log_two_gt_eighth]
    have hConj : expU (Complex.I • Y) =
        u e.1 * expU (Complex.I • A e.2 e.1) * (u e.1)⁻¹ := by
      simp only [expU_conj, Ad_smul, Y]
    change u e.1 * (expU (Complex.I • truncD S D A e.2 e.1) * U e.2 e.1) *
      (u (e.1 + unit _ e.2))⁻¹ = _
    rw [truncD_of_mem hNear, ← LatticeKappa.expU_mul_expU hBCH, ← hZ, hConj]
    simp only [Config.gauge]
    group
  · refine hpsi.trans_lt ((mul_le_mul_of_nonneg_left hSum (by norm_num : 0 ≤ (2 : ℝ))).trans_lt ?_)
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith only [hδ, hdδ]) (inv_pos.mpr hr)

end BlockFormDirichlet.LayerBump

namespace WalkLocal

open Lattices SeqDom SequenceAverages SmallFieldBlocks SFBounds BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N]

/-- **`ConeIsoP` at the points of `𝐁` under wide-field regularity** (the argument of
`Wf_analyticAt_and_good_of_wide_regular`, with `coneIsoP_regional`). -/
theorem coneIsoP_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L →
      21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))},
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)),
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      ∀ y ∈ detB S.toDomSeq, ∀ (P : RetainedSmallField.SignedPerm)
        (tr : ∀ l, Site (MultiscaleAverages.nn (hS S) S.mT S.k l)),
        P.ConeIsoP (hS S) S.mT S.k (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)) tr (S.toDomSeq.sc y)
          (crd S (S.toDomSeq.sc y) (S.ef y)) := by
  obtain ⟨c, hc, hBoxes⟩ := SFBounds.coneIsoP_regional ((L - 1) / 2) (by omega) G hGc (NeZero.pos N)
  let a := c / (2 * (L : ℝ) ^ 5)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL₅ := one_le_pow₀ hL₁ (n := 5)
  have ha : 0 < a := div_pos hc (by linarith only [hL₅])
  have hEa : (L : ℝ) ^ 5 * a = c / 2 := by
    have hne : (L : ℝ) ^ 5 ≠ 0 := by linarith only [hL₅]
    dsimp only [a]
    field_simp
  refine ⟨a, ha, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall y hy P tr
  let D := S.ef ⁻¹' ΩD
  let Y := truncD S D A
  have hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (S.L ^ S.mM) hR
  have hsize₀ : (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c := by
    have h := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hα₁).trans hSmall)
      (show 0 ≤ (L : ℝ) ^ 5 by positivity)
    rw [hSL, hEa] at h
    rw [mul_assoc, hSL]
    exact h.trans (by linarith only [hc])
  have hsize₁ : α₁ * S.L < c := by
    have hle : (L : ℝ) ≤ (L : ℝ) ^ 5 := le_self_pow₀ hL₁ (by norm_num)
    have hα := (le_add_of_nonneg_left (show 0 ≤ (S.L : ℝ) ^ S.mM * α₀ by positivity)).trans hSmall
    calc
      α₁ * S.L = (L : ℝ) * α₁ := by rw [hSL, mul_comm]
      _ ≤ (L : ℝ) * a := mul_le_mul_of_nonneg_left hα (zero_le_one.trans hL₁)
      _ ≤ (L : ℝ) ^ 5 * a := mul_le_mul_of_nonneg_right hle ha.le
      _ < c := by rw [hEa]; linarith only [hc]
  have hYc (μ : Fin 4) (z : Site (SequenceAverages.N0 S)) : Y μ z ∈ G.lieC := by
    change truncD S D A μ z ∈ G.lieC
    by_cases hz : z ∈ nearD S D
    · rw [truncD_of_mem hz]
      exact hAc μ z hz
    · rw [truncD_of_not_mem hz]
      exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hY := regCovField_truncD G hU hα₁ hWide hA
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨hyLat, hj, -⟩ := detB_facts S hy
  have hS₀ : hS S = (L - 1) / 2 := by simp [hS, hSL]
  exact hBoxes S hS₀ hRM hn hGG hWide U α₀ hα₀ hReg hU hsize₀ Y hYc α₁ hα₁
    (fun i μ z hz hz' _ _ => hY.value i μ z (Set.mem_univ z) hz hz') hsize₁ _ (fun _ _ _ _ => rfl) _ y hyLat hj
    (S.toDomSeq.mem_sc y) P tr

end WalkLocal

namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  RetainedGauge AxialReference

variable {N : ℕ}

/-- **The cone conditions of the isometries at the pairs of (iii)**: with the reblock of `pair_average_good`, at a
regular `U` with `Mα₀ ≤ a' ≤ a` and a pair of `PairDomain` with `a'`, the configuration `e^{i truncD(a₀A')}U` satisfies
`ConeIsoP` at the points of `𝐁` and `ConeIso` at the bonds of the layers of the old sequence, for every signed
permutation and every choice of translations of the levels (`coneIsoP_of_wide_regular`, `coneIso_of_wide_regular` at
the reblock; the argument of `pair_average_good`). -/
theorem pair_cone_iso [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ (M₁ R₁ : ℕ) (ϱ a : ℝ), 0 < a ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
    ∀ {a' : ℝ}, ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a' → a' ≤ a →
    ∀ p ∈ PairDomain hG (oldSeq S n) U a', ∀ (P : RetainedSmallField.SignedPerm)
      (tr : ∀ l, Site (nn (hS S) S.mT S.k l)),
      (∀ y : SequenceIndex.BPt (oldSeq S n), P.ConeIsoP (hS S) S.mT S.k
        (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
          (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))) tr y.1.1 (crd S y.1.1 y.1.2)) ∧
      (∀ c : SequenceIndex.LBond (oldSeq S n), P.ConeIso (hS S) S.mT S.k
        (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
          (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))) tr c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) := by
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  obtain ⟨m₁, R₁P, ρP, cBox, BBox, -, hm₁2, h21P, hρP, hcBox, hBBox, -, hFields⟩ :=
    RetainedVariational.retained_plaquette_fields R₀ hG hGc hconn 0
  obtain ⟨c₅, B₂, a₇, B_H, C₆, a₈, B₅, -, -, -, -, -, -, -, hF⟩ := hFields
  obtain ⟨aQ, haQ, hQan⟩ := BlockFormDirichlet.LayerBump.coneIso_of_wide_regular G hGc R₀.L hL3
  obtain ⟨aW, haW, hWan⟩ := WalkLocal.coneIsoP_of_wide_regular G hGc hconn R₀.L hL3
  set Lr' : ℝ := (R₀.L : ℝ) with hLr'
  have hLr0 : (0 : ℝ) < Lr' := by rw [hLr']; exact_mod_cast R₀.Lpos
  set Cpf : ℝ := RetainedVariational.retainedPlaquetteCoefficient R₀.L R₁P BBox with hCpf
  have hCpf1 : 1 ≤ Cpf := le_max_left _ _
  set bP : ℝ := (20 * Lr' + 3 * R₁P) * Lr' ^ m₁ * Lr' ^ 3 with hbP
  have hbP0 : 0 < bP := by rw [hbP]; positivity
  have hCQ0 : 0 < Cpf + 1 := by positivity
  refine ⟨R₀.L ^ (m₁ + 3), R₁P, ρP, min (cBox / bP) (min (aQ / (Cpf + 1)) (min (aW / (Cpf + 1)) 1)),
    lt_min (div_pos hcBox hbP0) (lt_min (div_pos haQ hCQ0) (lt_min (div_pos haW hCQ0) one_pos)), ?_⟩
  intro S n hSL hMM hRM6 hϱ ΩD hW U α₀ hα₀ hU a' hMα ha'a p hp P tr
  have hLS : (S.L : ℝ) = Lr' := by rw [hLr']; exact_mod_cast hSL
  have hLpos : 0 < S.L := S.Lpos
  have hMM' : S.L ^ (m₁ + 3) ≤ S.L ^ S.mM := by rwa [← hSL] at hMM
  have hm₁M : m₁ ≤ S.mM := by have := S.le_mM_of_pow_le hMM'; omega
  have hRMm : 6 * S.L * R₁P * S.L ^ m₁ ≤ S.R * S.L ^ S.mM :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLpos (Nat.le_add_right m₁ 3))).trans
      (by rw [hSL] at hRM6 ⊢; exact hRM6)
  have hRm : R₁P * S.L ^ m₁ ≤ S.R * S.L ^ S.mM :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))) hRMm
  have h10' : 10 * S.L ^ m₁ < S.L ^ S.mT := S.ten_mul_pow_lt_pow_mT hMM'
  have hWR := (isWide_reblock (oldSeq S n) m₁ hm₁M (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M) ΩD).2 hW
  have hUold := regularField_oldSeq hG S n hU
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hLpos
  have hα₀a : α₀ ≤ a' := le_trans (le_mul_of_one_le_left hα₀.le hM1) hMα
  have hLmα : (S.L : ℝ) ^ m₁ * α₀ ≤ a' := by
    have : (S.L : ℝ) ^ m₁ ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
      push_cast; exact pow_le_pow_right₀ (by exact_mod_cast hLpos) hm₁M
    exact le_trans (mul_le_mul_of_nonneg_right this hα₀.le) hMα
  have ha'0 : 0 ≤ a' := hα₀.le.trans hα₀a
  have hab : a' ≤ cBox / bP := ha'a.trans (min_le_left _ _)
  set α' : ℝ := Cpf * α₀ with hα'
  have hα'0 : 0 ≤ α' := by positivity
  have hbox : bP * α₀ ≤ cBox := by
    have := (le_div_iff₀ hbP0).1 (hα₀a.trans hab); linarith
  have hFapp := hF (oldSeq S n) hSL hm₁M (by
      refine max_le hϱ ?_
      have hc : ((6 * S.L * R₁P * S.L ^ m₁ : ℕ) : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRMm
      push_cast at hc
      rw [hLS] at hc
      have e : (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) = (S.R : ℝ) * Lr' ^ S.mM := by
        push_cast; rw [← hLS]; rfl
      rw [e]; linarith) h10'
  obtain ⟨-, hFU, -⟩ := hFapp
  have hRW0 := (hFU U α₀ hα₀ hUold hbox).1 _ le_rfl
  have transport : ∀ {R R' : SeqDom} (e : R = R') (V : Config N (SequenceAverages.N0 R)),
      R.toDomSeq.RegWide G m₁ V (Cpf * α₀) Set.univ true →
      R'.toDomSeq.RegWide G m₁ (cast (congrArg (fun F => Config N (SequenceAverages.N0 F)) e) V) (Cpf * α₀)
        Set.univ true := by
    intro R R' e V hV; cases e; exact hV
  have hRW := transport (Lattices.SeqDom.truncate_full (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
    (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M))) U hRW0
  have hcU : cast (congrArg (fun F => Config N (SequenceAverages.N0 F))
      (Lattices.SeqDom.truncate_full (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
        (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)))) U = U := cast_eq _ _
  rw [hcU] at hRW
  have hReg : (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)).toDomSeq.RegWide G m₁ U α' Set.univ :=
    fun j hj c s hc hZ => by
      obtain ⟨u, A, h1, h2, h3, -⟩ := hRW j hj c s hc hZ
      exact ⟨u, A, h1, h2, h3, fun h' => by cases h'⟩
  have hcov := regCov_of_pairDomain hG S n hp
  have hR21 : 21 * (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)).L ≤ (WalkLocal.retainedBaseReblock (oldSeq S n) m₁
        hm₁M (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)).R := by
    show 21 * S.L ≤ S.R * S.L ^ (S.mM - m₁)
    have hLpos' : 0 < S.L ^ m₁ := pow_pos S.Lpos _
    have e : S.R * S.L ^ S.mM = S.R * S.L ^ (S.mM - m₁) * S.L ^ m₁ := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm₁M]
    have h1 : R₁P ≤ S.R * S.L ^ (S.mM - m₁) := by
      rw [e] at hRm; exact le_of_mul_le_mul_right hRm hLpos'
    have h2 : 21 * S.L ≤ R₁P := by rw [hSL]; exact h21P
    omega
  have hsmall : ∀ b : ℝ, a' ≤ b / (Cpf + 1) → (S.L : ℝ) ^ m₁ * α' + a' ≤ b := fun b hb => by
    have e1 : (S.L : ℝ) ^ m₁ * α' = Cpf * ((S.L : ℝ) ^ m₁ * α₀) := by rw [hα']; ring
    have e3 : Cpf * ((S.L : ℝ) ^ m₁ * α₀) ≤ Cpf * a' := mul_le_mul_of_nonneg_left hLmα (by positivity)
    have e4 := (le_div_iff₀ hCQ0).1 hb
    rw [e1]; nlinarith only [e3, e4]
  have hQsm := hsmall aQ (ha'a.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hWsm := hsmall aW (ha'a.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hWide := (WalkLocal.retained_landau_wide_domain_conditions (S := WalkLocal.retainedBaseReblock (oldSeq S n)
    m₁ hm₁M (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)) ΩD hWR).1
  have hQ := hQan (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)) hSL hR21 (SFBounds.hn_of_mM _ hm₁2) hWide U α' hα'0
    hU.1 (fun j hj c s hc _ => hReg j hj c s hc (fun _ _ => trivial))
    (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) a' ha'0
    ⟨fun i μ x _ h1 h2 => hcov.value i μ x trivial h1 h2,
      fun i μ ν x _ _ h1 h2 h3 h4 => hcov.difference i μ ν x trivial trivial h1 h2 h3 h4⟩ hQsm
  have hWg := hWan (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)) hSL hR21 (SFBounds.hn_of_mM _ hm₁2) hWide U α' hα'0
    hU.1 (fun j hj c s hc _ => hReg j hj c s hc (fun _ _ => trivial))
    (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)
    (fun μ x _ => (GaugeGroup.lieCSubmodule hG).smul_mem _ (hp.1 μ x).1) a' ha'0
    ⟨fun i μ x _ h1 h2 => hcov.value i μ x trivial h1 h2,
      fun i μ ν x _ _ h1 h2 h3 h4 => hcov.difference i μ ν x trivial trivial h1 h2 h3 h4⟩ hWsm
  refine ⟨fun y => ?_, fun c => hQ c P tr⟩
  obtain ⟨hb, hTo⟩ := SFBounds.ptOfBP_spec (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
    (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)) y
  rw [← hTo]
  exact hWg _ hb P tr

/-! ### The averages at the bonds of the layers lie in `G^c` -/

/-- `((L²)⁻¹)^{j-1} ≤ L²((L²)⁻¹)ʲ` and `Lʲ ≤ L·L^{j-1}` for `L ≥ 1`. -/
lemma pow_prev_le {L : ℝ} (hL : 1 ≤ L) (j : ℕ) :
    ((L ^ 2)⁻¹) ^ (j - 1) ≤ L ^ 2 * ((L ^ 2)⁻¹) ^ j ∧ L ^ j ≤ L * L ^ (j - 1) := by
  have hL2 : (0 : ℝ) < L ^ 2 := pow_pos (by linarith) 2
  rcases j with _ | i
  · simp only [Nat.zero_sub, pow_zero, mul_one]
    exact ⟨by nlinarith, hL⟩
  · have e1 : L ^ 2 * ((L ^ 2)⁻¹) ^ (i + 1) = ((L ^ 2)⁻¹) ^ i := by
      rw [pow_succ ((L ^ 2)⁻¹) i, mul_comm (((L ^ 2)⁻¹) ^ i), ← mul_assoc, mul_inv_cancel₀ hL2.ne', one_mul]
    have e2 : L * L ^ i = L ^ (i + 1) := by ring
    rw [Nat.add_sub_cancel, e1, e2]
    exact ⟨le_rfl, le_rfl⟩

/-- **`PlaqWith` at the level `j` on `Ω_{j-1}`** at a regular `U` and a pair of `PairDomain` with `a` (`j - 1 ≤ n`),
with the numbers `(L²α₀/10, 2L²a)`: the plaquettes of `U` on `Ω_{j-1}` are at most `α₀(a₀/a_{j-1})² ≤ L²α₀(a₀/a_j)²`
(`RegularField` at `j - 1`), and on `Ω_{j-1}` the spacing of the old sequence is at least `a₀L^{j-1}`
(`pow_le_vbs'`), so that `Lʲ‖a₀A'‖ ≤ La_x‖A'‖ < La` and `L^{2j}‖∇_U(a₀A')‖ ≤ L²a_x²‖a₀⁻¹∇_UA'‖ < L²a`. -/
lemma plaqWith_prev [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {n j : ℕ} (hj : j ≤ S.k)
    (hjn : j - 1 ≤ n) {U : Config N (SequenceAverages.N0 S)} {α₀ : ℝ} (hU : RetainedGauge.RegularField S hG U α₀)
    (hα₀ : 0 ≤ α₀) {a : ℝ} {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (hp : p ∈ PairDomain hG (oldSeq S n) U a) :
    PlaqWith G S j (S.ef ⁻¹' S.Ω (j - 1)) U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)
      ((S.L : ℝ) ^ 2 * α₀ / 10) (2 * (S.L : ℝ) ^ 2 * a) := by
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith
  obtain ⟨hpp, hpl⟩ := pow_prev_le hL1 j
  have hratio : (SequenceAverages.a0 S / sp S.L S.k (j - 1)) ^ 2 = (((S.L : ℝ) ^ 2)⁻¹) ^ (j - 1) := by
    have hsp : sp S.L S.k (j - 1) = (S.L : ℝ) ^ (j - 1) * SequenceAverages.a0 S := rfl
    rw [hsp, div_mul_cancel_right₀ ha0.ne', inv_pow, ← pow_mul, inv_pow, ← pow_mul, mul_comm (j - 1) 2]
  have ha : 0 ≤ a := (mul_nonneg (WalkLocal.vectorBlockSpacing_pos _ 0).le (norm_nonneg _)).trans
    (hp.2 0 0).1.le
  have hLL : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
  have hLa : (S.L : ℝ) * a ≤ (S.L : ℝ) ^ 2 * a := mul_le_mul_of_nonneg_right hLL ha
  have hL2a : 0 ≤ (S.L : ℝ) ^ 2 * a := mul_nonneg (pow_nonneg hL0.le 2) ha
  have hnorm : ∀ μ x, ‖(((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) μ x‖ =
      SequenceAverages.a0 S * ‖p.1 μ x‖ := fun μ x => by
    simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (SequenceAverages.a0_pos (oldSeq S n))]
    rfl
  have hv : ∀ x, S.ef x ∈ S.Ω (j - 1) →
      SequenceAverages.a0 S * (S.L : ℝ) ^ (j - 1) ≤ WalkLocal.vectorBlockSpacing (oldSeq S n) x := fun x hx =>
    pow_le_vbs' (oldSeq S n) (i := j - 1) (by rw [oldSeq_Ω_le S hjn]; exact hx)
  have hval : ∀ μ x, S.ef x ∈ S.Ω (j - 1) →
      (S.L : ℝ) ^ j * ‖(((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) μ x‖ ≤ S.L * a := fun μ x hx => by
    rw [hnorm]
    have h1 := hv x hx
    have h2 := (hp.2 μ x).1
    have h3 : (S.L : ℝ) ^ j * (SequenceAverages.a0 S * ‖p.1 μ x‖) ≤
        S.L * (WalkLocal.vectorBlockSpacing (oldSeq S n) x * ‖p.1 μ x‖) :=
      calc (S.L : ℝ) ^ j * (SequenceAverages.a0 S * ‖p.1 μ x‖)
          ≤ S.L * (S.L : ℝ) ^ (j - 1) * (SequenceAverages.a0 S * ‖p.1 μ x‖) :=
            mul_le_mul_of_nonneg_right hpl (by positivity)
        _ = S.L * ((SequenceAverages.a0 S * (S.L : ℝ) ^ (j - 1)) * ‖p.1 μ x‖) := by ring
        _ ≤ S.L * (WalkLocal.vectorBlockSpacing (oldSeq S n) x * ‖p.1 μ x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hL0.le
    exact h3.trans (mul_le_mul_of_nonneg_left h2.le hL0.le)
  refine ⟨fun μ ν x h0 h1 h2 h3 => ?_, fun μ x => (GaugeGroup.lieCSubmodule hG).smul_mem _ (hp.1 μ x).1,
    fun μ x h0 _ => (hval μ x h0).trans (by linarith), fun μ μ' ν x h0 _ _ _ _ => ?_⟩
  · by_cases hμν : μ = ν
    · subst hμν
      have e : plaq U μ μ x = 1 := by rw [plaq_eq]; group
      rw [e, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (pow_nonneg hL0.le 2) hα₀)
        (by norm_num))) (by positivity)
    · have := (hU.2 (j - 1) (by omega)).1 μ ν x hμν ⟨h0, h1, h2, h3⟩
      rw [hratio] at this
      have h4 := mul_le_mul_of_nonneg_left hpp hα₀
      linarith
  · have hv1 := hval μ x h0
    have hd : WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 2 *
        ‖(((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ))⁻¹ •
          (Ad (U μ' x) (p.1 ν (x + unit (SequenceAverages.N0 S) μ')) - p.1 ν x)‖ < a := (hp.2 ν x).2.2 μ'
    have hdiff : ‖Ad (U μ' x) ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) ν (x + unit _ μ')) -
        (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) ν x‖ =
        SequenceAverages.a0 S ^ 2 * ‖(((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ))⁻¹ •
          (Ad (U μ' x) (p.1 ν (x + unit _ μ')) - p.1 ν x)‖ := by
      simp only [Pi.smul_apply, Ad_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (SequenceAverages.a0_pos (oldSeq S n))]
      show SequenceAverages.a0 S * _ = SequenceAverages.a0 S ^ 2 * ((SequenceAverages.a0 S)⁻¹ * _)
      field_simp
    rw [hdiff]
    have hLj : (S.L : ℝ) ^ j * SequenceAverages.a0 S ≤ S.L * WalkLocal.vectorBlockSpacing (oldSeq S n) x := by
      have h5 := mul_le_mul_of_nonneg_right hpl ha0.le
      have h6 := mul_le_mul_of_nonneg_left (hv x h0) hL0.le
      linarith
    have hsq : ((S.L : ℝ) ^ j) ^ 2 * SequenceAverages.a0 S ^ 2 ≤
        (S.L : ℝ) ^ 2 * WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 2 := by
      rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hLj 2
    have hD := norm_nonneg ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ))⁻¹ •
      (Ad (U μ' x) (p.1 ν (x + unit _ μ')) - p.1 ν x))
    have hB := mul_le_mul_of_nonneg_right hsq hD
    have hE := mul_le_mul_of_nonneg_left hd.le (pow_nonneg hL0.le 2)
    linarith

/-- **The blocks of the ends of a bond of a layer lie in `Ω_{j-1}`**: for `y ∈ T^{(j)}` with `y` or `y + a_je_μ` in
`Ω_j`, the fine sites of `Bʲ(y)` and `Bʲ(y + a_je_μ)` are within `a_j/2 + a_j ≤ 3a_j` of the end in `Ω_j`
(`dist_step_le`), so they lie in `Ω_{j-1}` (`layer_bonds_i_four`). -/
lemma blockN_layer_prev (S : SeqDom) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {j : ℕ} (hj : j ≤ S.k)
    {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.TL j) {μ : Fin 4}
    (he : y ∈ S.Ω j ∨ y + SequenceIndex.step S j μ ∈ S.Ω j) :
    blockN S j (crd S j y) ⊆ S.ef ⁻¹' S.Ω (j - 1) ∧
      blockN S j (crd S j y + unit _ μ) ⊆ S.ef ⁻¹' S.Ω (j - 1) := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hst := dist_step_le S j μ y
  have hl0 : levelPoint S j (crd S j y) = y := levelPoint_crd S hj hy
  have hl1 : levelPoint S j (crd S j y + unit _ μ) = y + SequenceIndex.step S j μ := by
    rw [RetainedInteriorStraddling.levelPoint_step S hj, hl0]
  have key : ∀ z, dist z y ≤ 3 / 2 * sp S.L S.k j → z ∈ S.Ω (j - 1) := by
    intro z hz
    rcases he with he | he
    · exact S.layer_bonds_i_four hRM hj he (by linarith)
    · exact S.layer_bonds_i_four hRM hj he (by linarith [dist_triangle z y (y + SequenceIndex.step S j μ)])
  refine ⟨fun x hx => key (S.ef x) ?_, fun x hx => key (S.ef x) ?_⟩
  · have hx' : dist (S.ef x) (levelPoint S j (crd S j y)) ≤ sp S.L S.k j / 2 := hx
    rw [hl0] at hx'
    linarith
  · have hx' : dist (S.ef x) (levelPoint S j (crd S j y + unit _ μ)) ≤ sp S.L S.k j / 2 := hx
    rw [hl1] at hx'
    linarith [dist_triangle (S.ef x) (y + SequenceIndex.step S j μ) y, dist_comm y (y + SequenceIndex.step S j μ)]

/-- **The configuration and its averages at the bonds of the layers lie in `G^c`** at the pairs of (iii) (`hW` and `hM`
of `unit_lattice_iv_iso_of`): `W = e^{ia₀A'}U` is a product of `e^{ia₀A'} ∈ G^c` and `U ∈ G ⊆ G^c`; for a bond
`c = (j, y, μ)` of a layer of the old sequence, `j ≤ n` (the layers above `n` are empty), the blocks of its ends lie in
`Ω_{j-1}` (`blockN_layer_prev`), on which `PlaqWith` holds at the level `j` (`plaqWith_prev`), so that
`Mʲ(W)(c) = e^{iX(c)}Mʲ(U)(c)` with `X(c) ∈ 𝔤^c` (`ulf_decomp`, `ulf_lieC`) and `Mʲ(U)(c) = V_B(c) ∈ G`
(`VBchain_mem`); `G ⊆ G^c` for connected `G` (`carrier_le_complexified`). -/
theorem pair_layer_mem [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ a : ℝ, 0 < a ∧ ∀ (S : SeqDom) (n : ℕ), hS S = h → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → RetainedGauge.RegularField S hG U α₀ →
    ∀ {a' : ℝ}, α₀ ≤ a' → a' ≤ a → ∀ p ∈ PairDomain hG (oldSeq S n) U a',
      (∀ μ x, AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) μ x ∈ G.complexified) ∧
      ∀ c : SequenceIndex.LBond (oldSeq S n), RetainedSmallField.SignedPerm.mLB (oldSeq S n)
        (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) c ∈ G.complexified := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  obtain ⟨cd, Cd, hcd, -, hDec⟩ := ulf_decomp G hGc hN h hh
  obtain ⟨cl, hcl, hLie⟩ := ulf_lieC G hGc hN h hh
  set K : ℝ := (2 * (h : ℝ) + 1) ^ 2 / 10 + 2 * (2 * (h : ℝ) + 1) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  have hm : 0 < min cd cl := lt_min hcd hcl
  refine ⟨min cd cl / (2 * K), by positivity, ?_⟩
  intro S n hSh hRM U α₀ hα₀ hU a' hαa' ha' p hp
  have hLS : (S.L : ℝ) = 2 * (h : ℝ) + 1 := by rw [L_eq S, hSh]; push_cast; ring
  have hlie : ∀ μ x, (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) μ x ∈ G.lieC := fun μ x =>
    (GaugeGroup.lieCSubmodule hG).smul_mem _ (hp.1 μ x).1
  have hexp : ∀ X ∈ G.lieC, expU (Complex.I • X) ∈ G.complexified := fun X hX =>
    Subgroup.subset_closure ⟨X, hX, rfl⟩
  have hGG : ∀ g ∈ G.carrier, g ∈ G.complexified := fun g hg =>
    AverageHolo.carrier_le_complexified G hGc hconn hg
  refine ⟨fun μ x => G.complexified.mul_mem (hexp _ (hlie μ x)) (hGG _ (hU.1 μ x)), ?_⟩
  rintro ⟨⟨j, y, μ⟩, hjk, hyT, hend, _, _⟩
  have hend' : y ∈ (oldSeq S n).Ω j ∨ y + SequenceIndex.step (oldSeq S n) j μ ∈ (oldSeq S n).Ω j := hend
  have hjn : j ≤ n := by
    by_contra hjn
    rw [oldSeq_Ω_gt S (not_le.mp hjn)] at hend'
    simp only [Set.mem_empty_iff_false, or_self] at hend'
  rw [oldSeq_Ω_le S hjn] at hend'
  have hj : j ≤ S.k := hjk
  obtain ⟨hb0, hb1⟩ := blockN_layer_prev S hRM hj hyT hend'
  have hPW := plaqWith_prev hG S hj (by omega) hU hα₀ hp
  have hα : 0 ≤ (S.L : ℝ) ^ 2 * α₀ / 10 := div_nonneg (mul_nonneg (sq_nonneg _) hα₀) (by norm_num)
  have hα₁ : 0 ≤ 2 * (S.L : ℝ) ^ 2 * a' := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hα₀.trans hαa')
  have hsm : (S.L : ℝ) ^ 2 * α₀ / 10 + 2 * (S.L : ℝ) ^ 2 * a' < min cd cl := by
    have h1 : (S.L : ℝ) ^ 2 * α₀ / 10 + 2 * (S.L : ℝ) ^ 2 * a' ≤ K * a' := by
      rw [hLS, hK]; nlinarith [mul_le_mul_of_nonneg_left hαa' (sq_nonneg (2 * (h : ℝ) + 1))]
    have h2 : K * a' ≤ K * (min cd cl / (2 * K)) := mul_le_mul_of_nonneg_left ha' hK0.le
    have e : K * (min cd cl / (2 * K)) = min cd cl / 2 := by
      rw [mul_div_assoc', mul_comm (2 : ℝ) K, mul_div_mul_left _ _ hK0.ne']
    linarith
  obtain ⟨hdec, -, hVB⟩ := hDec S hSh j hj _ U hU.1 _ _ _ hα hα₁ (hsm.trans_le (min_le_left _ _)) hPW μ
    (crd S j y) hb0 hb1
  have hX := hLie S hSh j hj _ U hU.1 _ _ _ hα hα₁ (hsm.trans_le (min_le_right _ _)) hPW μ (crd S j y) hb0 hb1
  have hU' := (congrArg (· ∈ G.complexified) hVB).mpr
    (hGG _ (SFBounds.VBchain_mem (h := hS S) (m := S.mT) (k := S.k) G hGc U hU.1 j μ (crd S j y)))
  exact (congrArg (· ∈ G.complexified) hdec).mpr (G.complexified.mul_mem (hexp _ hX) hU')

/-! ### The conditions of the isometries at the bonds of `𝖼(𝒪)` -/

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The conditions of the isometries at the bonds of `𝖼(𝒪)`** at the pairs of (iii): for `c ∈ 𝖼(𝒪)`, every signed
permutation and every translation, `V^{(n)} = Mⁿ(e^{ia₀A'}U)` satisfies `BondIso` at `c`, and the loops of the image of
`c` at the transported configuration are within `¼`. On the two blocks of `c`, `Mⁿ(U)` is a local `G`-field with
plaquettes at most `2α₀` (`step_box_regular`), and so is its `G`-extension (`gExt`); on the bonds of the two blocks
`V^{(n)} = e^{iX}Mⁿ(U)` with `‖X‖ ≤ C·2a` (`step_decomp`, `blockN_inBc_omega`); `bondIso_of_core` gives the conditions
at `e^{iX}gExt(Mⁿ(U))`, which agrees with `V^{(n)}` on the bonds of the box of `c` (`bondIso_congr`). -/
theorem pair_bondIso_top [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ}, n < S.k → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ {U : Config N (SequenceAverages.N0 S)} {α₀ : ℝ}, RetainedGauge.RegularField S hG U α₀ → 0 ≤ α₀ → α₀ ≤ c →
      ∀ {a : ℝ} {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)},
      p ∈ PairDomain hG (oldSeq S n) U a → a ≤ c →
      ∀ c' ∈ cO S n, ∀ (P : RetainedSmallField.SignedPerm) (t : Site (nn (hS S) S.mT S.k n)),
        P.BondIso t (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n)
          (cm (hS S) S.mT S.k n c') c'.1 (hS S) ∧
        LoopsWithin (P.config t
          (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n))
          (P.cImg t (cm (hS S) S.mT S.k n c') c'.1 (hS S)) (P.σ c'.1) (hS S) (1 / 4) := by
  obtain ⟨ε, hε, hReg⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc h hh
  obtain ⟨cd, C, hcd, hC, hDec⟩ := step_decomp hG hGc hN h hh
  obtain ⟨cb, hcb, hcore⟩ := RetainedSmallField.SignedPerm.bondIso_of_core (N := N) h
  have hL := Lr_pos h
  refine ⟨min (min (ε / Lr h ^ 2) (cb / 2)) (min (cd / 3) (cb / (2 * (C + 1)))),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)), ?_⟩
  intro S hSh n hn hRM U α₀ hU hα₀ hα₀c a p hp hac c' hc P t
  subst hSh
  have hLS : (S.L : ℝ) = Lr (hS S) := by simp only [Lr]; exact_mod_cast L_eq S
  have c1 : α₀ ≤ ε / Lr (hS S) ^ 2 := hα₀c.trans ((min_le_left _ _).trans (min_le_left _ _))
  have c2 : α₀ ≤ cb / 2 := hα₀c.trans ((min_le_left _ _).trans (min_le_right _ _))
  have c4 : α₀ ≤ cd / 3 := hα₀c.trans ((min_le_right _ _).trans (min_le_left _ _))
  have c4' : a ≤ cd / 3 := hac.trans ((min_le_right _ _).trans (min_le_left _ _))
  have c5 : a ≤ cb / (2 * (C + 1)) := hac.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha : 0 ≤ a := (mul_nonneg (WalkLocal.vectorBlockSpacing_pos _ 0).le (norm_nonneg _)).trans (hp.2 0 0).1.le
  have hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε := by
    rw [hLS]; have := (le_div_iff₀ (by positivity)).1 c1; linarith
  have hsm : α₀ / 10 + 2 * a < cd := by linarith
  have hX : C * (2 * a) ≤ cb := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))).1 c5
    nlinarith [mul_nonneg hC ha]
  obtain ⟨hLoc, hP⟩ := step_box_regular S hG U hReg hU hα₀ hαε hRM hn c'.2 c'.1 hc
  -- the plaquettes of the `G`-extension on the two blocks
  have hP' : ∀ μ' ν x, PlaqIn (boxR (up (hS S) S.mT S.k n c'.2) (loD (hS S)) (hiD (hS S) c'.1 c'.1)) μ' ν x →
      hs (((plaq (gExt G (RetainedGauge.averaged S U n)) μ' ν x : GLN) : Mat) - 1) ≤ 2 * α₀ := by
    have hBoxEq : boxR (up (hS S) S.mT S.k n c'.2) (loD (hS S)) (hiD (hS S) c'.1 c'.1) =
        RetainedAxialSmallness.twoBlocks (up (hS S) S.mT S.k n c'.2) (hS S) c'.1 := by
      unfold RetainedAxialSmallness.twoBlocks loD loB hiD hiB
      simp only [or_self]
    rw [hBoxEq]
    intro μ' ν x ⟨m1, m2, m3, m4⟩
    have m4' : x + unit _ ν + unit _ μ' ∈ RetainedAxialSmallness.twoBlocks (up (hS S) S.mT S.k n c'.2) (hS S) c'.1 := by
      rwa [add_right_comm]
    rw [SmallPlaquettes.plaq_congr (gExt G _) _ μ' ν x (gExt_eq (localGauge_pos hLoc m1 m2))
      (gExt_eq (localGauge_pos hLoc m2 m4)) (gExt_eq (localGauge_pos hLoc m3 m4'))
      (gExt_eq (localGauge_pos hLoc m1 m3))]
    exact hP μ' ν x ⟨m1, m2, m3, m4⟩
  have hn4 : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n := four_h_le_nn S hn
  -- the exponent of `step_decomp` on the bonds of the box
  have hXb : ∀ ρ z, BoxBond (up (hS S) S.mT S.k n c'.2) (hS S) c'.1 ρ z →
      ‖ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) ρ z‖ ≤ C * (2 * a) := fun ρ z hz =>
    (hDec S rfl hn hU hα₀ hp hsm ρ z (blockN_inBc_omega S hn hRM hc hz.1)
      (blockN_inBc_omega S hn hRM hc hz.2)).2.1
  have hb := hcore P (gExt G (RetainedGauge.averaged S U n)) (gExt_isG G _).gauge hn4 t (up (hS S) S.mT S.k n c'.2)
    c'.1 (2 * α₀) (C * (2 * a)) (by positivity) (by positivity) (by linarith) hX hP'
    (ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) hXb
  refine P.bondIso_congr (by omega) t _ c'.1 (fun ν z hz => ?_) hb.1 hb.2
  -- on the bonds of the box of `c`, `e^{iX}gExt(Mⁿ(U)) = Mⁿ(e^{ia₀A'}U)`
  have m1 := mem_twoBlocks (μ := c'.1) hz.1
  have m2 := mem_twoBlocks (μ := c'.1) hz.2
  have hdec := (hDec S rfl hn hU hα₀ hp hsm ν z (blockN_inBc_omega S hn hRM hc hz.1)
    (blockN_inBc_omega S hn hRM hc hz.2)).1
  rw [hdec]
  show expU (Complex.I • _) * gExt G (RetainedGauge.averaged S U n) ν z = _
  rw [gExt_eq (localGauge_pos hLoc m1 m2)]
  rfl

/-! ### The agreement of `Mⁿ(rW)` and `r_nMⁿ(W)`, the isometry data, and the values on `𝖻^*(𝒪)` -/

/-- **A bond of the level `n` with an end in `Ω_n` is a bond of the layer `n` of the old sequence**: the layers above
`n` of the old sequence are empty. -/
lemma isLayerBond_old (S : SeqDom) {n : ℕ} (hnk : n ≤ S.k) (κ : Fin 4) (y : Site (nn (hS S) S.mT S.k n))
    (hy : levelPoint S n y ∈ S.Ω n ∨ levelPoint S n (y + unit _ κ) ∈ S.Ω n) :
    SequenceIndex.IsLayerBond (oldSeq S n) (n, levelPoint S n y, κ) := by
  have e := RetainedInteriorStraddling.levelPoint_step S hnk y κ
  refine ⟨hnk, levelPoint_mem_lattice S hnk y, ?_, ?_, ?_⟩
  · dsimp only
    rw [oldSeq_Ω_le S le_rfl]
    rcases hy with h1 | h1
    · exact Or.inl h1
    · rw [e] at h1; exact Or.inr h1
  · dsimp only
    rw [oldSeq_Ω_gt S (Nat.lt_succ_self n)]; exact fun h => h
  · dsimp only
    rw [oldSeq_Ω_gt S (Nat.lt_succ_self n)]; simp

/-- **The values of `Mⁿ(W)` at the bonds of the level `n` with an end in `Ω_n` lie in `G^c`** when the averages at the
bonds of the layers of the old sequence do (`isLayerBond_old`, `levelCoordinates`). -/
lemma vq_mem_of_mLB [NeZero N] {G : GaugeGroup N} (S : SeqDom) {n : ℕ} (hnk : n ≤ S.k)
    (W : Config N (SequenceAverages.N0 (oldSeq S n)))
    (hM : ∀ c : SequenceIndex.LBond (oldSeq S n), RetainedSmallField.SignedPerm.mLB (oldSeq S n) W c ∈ G.complexified)
    (κ : Fin 4) (y : Site (nn (hS S) S.mT S.k n))
    (hy : levelPoint S n y ∈ S.Ω n ∨ levelPoint S n (y + unit _ κ) ∈ S.Ω n) :
    Vq (hS S) S.mT S.k W n κ y ∈ G.complexified := by
  have h1 := hM ⟨(n, levelPoint S n y, κ), isLayerBond_old S hnk κ y hy⟩
  have e : crd S n (levelPoint S n y) = y := RetainedInteriorStraddling.levelCoordinates S hnk y
  exact (congrArg (fun z => Vq (hS S) S.mT S.k W n κ z ∈ G.complexified) e).mp h1

/-- **`Mⁿ(rW) = r_nMⁿ(W)` at the bonds of the level `n` with an end in `Ω_n`**, given `ConeIso` at the bonds of the
layers of the old sequence: such a bond `(ν, z)` is the image of a bond `b` with an end in `Ω_n` (`ends_iso`,
`levelPoint_iso_mem`), a bond of the layer `n` of the old sequence (`isLayerBond_old`), whose `ConeIso` gives `ConeM`
at `(ν, z)` (`coneM_of_coneIso`) and the transport there (`Mpow_config_at`). -/
lemma Mpow_config_omega (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hdims : ∀ l, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l) (P : RetainedSmallField.SignedPerm)
    {t : Site (SequenceAverages.N0 (oldSeq S n))} (ht : S.ef t ∈ S.TL (n + 1))
    (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i) (W : Config N (SequenceAverages.N0 (oldSeq S n)))
    (hc : ∀ c : SequenceIndex.LBond (oldSeq S n), P.ConeIso (hS S) S.mT S.k W
      (fun j => RetainedSmallField.SignedPerm.levelTrans S j t) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (ν : Fin 4) (z : Site (nn (hS S) S.mT S.k n))
    (hz : levelPoint S n z ∈ S.Ω n ∨ levelPoint S n (z + unit _ ν) ∈ S.Ω n) :
    Vq (hS S) S.mT S.k (P.config t W) n ν z =
      P.config (RetainedSmallField.SignedPerm.levelTrans S n t) (Vq (hS S) S.mT S.k W n) ν z := by
  have hnk : n ≤ S.k := by omega
  obtain ⟨⟨κ, y⟩, hb⟩ : ∃ b, P.bondImg (RetainedSmallField.SignedPerm.levelTrans S n t) b = (ν, z) :=
    ⟨_, (P.bondEquiv (RetainedSmallField.SignedPerm.levelTrans S n t)).apply_symm_apply (ν, z)⟩
  have hQ : ∀ x : Site (nn (hS S) S.mT S.k n),
      levelPoint S n (P.apply x + RetainedSmallField.SignedPerm.levelTrans S n t) ∈ S.Ω n ↔ levelPoint S n x ∈ S.Ω n :=
    fun x => P.levelPoint_iso_mem S (Nat.le_succ n) hn t ht hΩ n x
  have hends := (P.ends_iso (RetainedSmallField.SignedPerm.levelTrans S n t) (fun x => levelPoint S n x ∈ S.Ω n) hQ
    (κ, y)).1 (by rw [hb]; exact hz)
  have hci := hc ⟨(n, levelPoint S n y, κ), isLayerBond_old S hnk κ y hends⟩
  have hcrd : crd S n (levelPoint S n y) = y := RetainedInteriorStraddling.levelCoordinates S hnk y
  rw [hcrd] at hci
  have hM := P.coneM_of_coneIso (hS S) S.mT S.k hdims (n + 1) (fun j => RetainedSmallField.SignedPerm.levelTrans S j t)
    (fun j hj => RetainedSmallField.SignedPerm.up_levelTrans S hj hn t ht) hn W n (Nat.le_succ n) κ y hci
  rw [hb] at hM
  have key := P.Mpow_config_at (hS S) S.mT S.k hdims (n + 1) hn
    (fun j => RetainedSmallField.SignedPerm.levelTrans S j t)
    (fun j hj => RetainedSmallField.SignedPerm.up_levelTrans S hj hn t ht) W n (Nat.le_succ n) ν z hM
  have h0 : RetainedSmallField.SignedPerm.levelTrans S 0 t = t := RetainedSmallField.SignedPerm.levelTrans_zero S t
  rw [h0] at key
  exact key

/-- **`UnitAgree(Mⁿ(rW), r_nMⁿ(W))`** given `ConeIso` at the bonds of the layers of the old sequence: the bonds of the
boxes `B¹(c)`, `c ∈ 𝖼(𝒪)`, and of the blocks of the centres of `Γ_{n+1}` have their ends in `Ω_n`
(`blockN_inBc_omega`, `levelPoint_mem_of_blockN`), where `Mpow_config_omega` applies. -/
lemma unitAgree_of_cones (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hdims : ∀ l, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l) (P : RetainedSmallField.SignedPerm)
    {t : Site (SequenceAverages.N0 (oldSeq S n))} (ht : S.ef t ∈ S.TL (n + 1))
    (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i) (W : Config N (SequenceAverages.N0 (oldSeq S n)))
    (hc : ∀ c : SequenceIndex.LBond (oldSeq S n), P.ConeIso (hS S) S.mT S.k W
      (fun j => RetainedSmallField.SignedPerm.levelTrans S j t) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) :
    UnitAgree S n (Vq (hS S) S.mT S.k (P.config t W) n)
      (P.config (RetainedSmallField.SignedPerm.levelTrans S n t) (Vq (hS S) S.mT S.k W n)) := by
  have hn' : n < S.k := by omega
  have hz : ∀ c ∈ cO S n, ∀ z, InBc (cm (hS S) S.mT S.k n c) (hS S) c.1 z → levelPoint S n z ∈ S.Ω n :=
    fun c hc z hz => levelPoint_mem_of_blockN S hn'.le (blockN_inBc_omega S hn' hRM hc hz)
  refine ⟨by have := four_h_le_nn S hn'; omega, fun c hcO ν z hb => ?_, fun y hy ν z h1 _ => ?_⟩
  · exact Mpow_config_omega S hn hdims P ht hΩ W hc ν z (Or.inl (hz c hcO z hb.1))
  · have hc0 : ((0 : Fin 4), y) ∈ cO S n := Or.inl hy.1.1
    exact Mpow_config_omega S hn hdims P ht hΩ W hc ν z (Or.inl (hz _ hc0 z (Or.inl h1)))

/-- **The isometry data of the old sequence** for an isometry of `T^{(n+1)}` preserving the domains: the layers and the
points of `𝐁` of the old sequence have scales at most `n`, its domains above `n` being empty. -/
lemma isoData_old (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (P : RetainedSmallField.SignedPerm)
    {t : Site (SequenceAverages.N0 (oldSeq S n))} (ht : S.ef t ∈ S.TL (n + 1))
    (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i) : P.IsoData (oldSeq S n) n t where
  le_k := by show n ≤ S.k; omega
  mem := RetainedSmallField.SignedPerm.TL_anti S (Nat.le_succ n) ht
  dom i z := by
    by_cases hi : i ≤ n
    · rw [oldSeq_Ω_le S hi]; exact hΩ i z
    · rw [oldSeq_Ω_gt S (not_le.mp hi)]; simp
  lev q hq := by
    by_contra h
    have h1 := hq.2.2.1
    rw [oldSeq_Ω_gt S (not_le.mp h)] at h1
    simp at h1
  levB q hq := by
    by_contra h
    have h1 : q.2 ∈ (oldSeq S n).Ω q.1 := hq.2.1.1
    rw [oldSeq_Ω_gt S (not_le.mp h)] at h1
    simp at h1
  empty j hj := oldSeq_Ω_gt S hj

end RetainedUnit

end CoreLean
