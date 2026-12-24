module

public import CoreLean.ParamLocJ
public import CoreLean.GridDG13
public import CoreLean.LANormTransport
public import CoreLean.LARemTransport

@[expose] public section

/-! # The potential of the triple under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the field is the function of the triple, and the
potential of the triple (`retainedTripleSetPotential`, the function `𝖵` whose gradient enters the fixed point) is formed
from pairings of forms supported on `Z`, the Hessian `Δ(𝐔)`, and `𝖵₀(𝐔; A) = 𝒜(e^{iaA}𝐔) − 𝒜(𝐔) − ⟨A, J(𝐔)⟩ − ½⟨A,
Δ(𝐔)A⟩`. Two forms on the two tori are *carried* (`Carried`) if the second takes the values of the first at the images
of the sites of `X`, the first vanishes off `𝐞⁻¹Z`, and the second off the image. For configurations which agree on the
boxes of the radius `4` about the sites of `𝐞⁻¹Z` (`hbox`):
* the pairing of carried forms with forms agreeing on `𝐞⁻¹Z` is the same (`pair1_carried`, a sum over the corresponding
  sites, `sum_transport`), so is the pairing with the Hessian (`hess_carried`, `hessOp_agree`), and the currents
  `J(𝐔)` agree on `𝐞⁻¹Z` (`current_agree`);
* the difference of the actions of the moved and the unmoved configuration is a sum over the plaquettes with a link in
  the support, which start within distance `1` of `𝐞⁻¹Z` (`actionTerm_congr`), and those of the two tori agree
  (`plaq_agree`): `actionDiff_carried`; so `𝖵₀` agrees (`V0_carried`);
* the potential of the triple at a transported supported form is that at the form, when the linearising steps and the
  operators `H` are carried and the sources agree on `𝐞⁻¹Z` (`potential_transport`).
* `Carried`, `carried_spaceMap`, `pair1_carried`, `hess_carried`, `actionDiff_carried`, `V0_carried`, `zRowMap_sub`,
  `piFun_zRowMap`, `potential_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}
  {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))}

variable (G) in
/-- `2·4 < N₀` in both settings. -/
lemma eight_lt_N0 : (2 * 4 : ℤ) < (SequenceAverages.N0 G.T : ℤ) ∧ (2 * 4 : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
  have h1 := G.hsm40
  have h2 := G.hsm40'
  have hp : 1 ≤ G.S.L ^ (G.mw + G.n) := Nat.one_le_pow _ _ G.S.Lpos
  constructor
  · have : 8 < SequenceAverages.N0 G.T := by
      show 8 < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast this
  · have : 8 < SequenceAverages.N0 G.T' := by
      show 8 < SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC'); omega
    exact_mod_cast this

variable (G) in
/-- `τ` keeps the offsets of size at most `4` between sites of `X`. -/
lemma map_ofs4 {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) {w : Fin 4 → ℤ} (hw : ∀ i, |w i| ≤ 4)
    (hxw : ofs x w ∈ G.X) : G.τ.map (ofs x w) = ofs (G.τ.map x) (w ∘ G.τ.σ.symm) := by
  have h1 : (2 * 4 : ℤ) < (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := (G.eight_lt_N0).1
  have h2 : (2 * 4 : ℤ) < (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := (G.eight_lt_N0).2
  exact G.τ.map_ofs hx hxw (fun i => by have := hw i; omega) (fun i => by have := hw i; omega)

variable (G) in
/-- **Carried forms**: the second takes the values of the first at the images of the sites of `X`, and they vanish off
`𝐞⁻¹Z` and its image. -/
def Carried (Z : Set (Tor (ellT G.T.L G.T.mT))) (A : Form1 N (SequenceAverages.N0 G.T))
    (A' : Form1 N (SequenceAverages.N0 G.T')) : Prop :=
  (∀ z ∈ G.X, ∀ μ, A' (G.τ.σ μ) (G.τ.map z) = A μ z) ∧
    (∀ μ y, A' μ y ≠ 0 → ∃ z ∈ G.T.ef ⁻¹' Z, G.τ.map z = y) ∧ (∀ μ z, z ∉ G.T.ef ⁻¹' Z → A μ z = 0)

lemma Carried.sub {A B : Form1 N (SequenceAverages.N0 G.T)} {A' B' : Form1 N (SequenceAverages.N0 G.T')}
    (hA : G.Carried Z A A') (hB : G.Carried Z B B') : G.Carried Z (A - B) (A' - B') := by
  refine ⟨fun z hz μ => ?_, fun μ y hy => ?_, fun μ z hz => ?_⟩
  · show A' (G.τ.σ μ) (G.τ.map z) - B' (G.τ.σ μ) (G.τ.map z) = A μ z - B μ z
    rw [hA.1 z hz μ, hB.1 z hz μ]
  · by_cases h : A' μ y = 0
    · have hb : B' μ y ≠ 0 := by
        intro hb; apply hy; show A' μ y - B' μ y = 0; rw [h, hb, sub_zero]
      exact hB.2.1 μ y hb
    · exact hA.2.1 μ y h
  · show A μ z - B μ z = 0
    rw [hA.2.2 μ z hz, hB.2.2 μ z hz, sub_zero]

/-- A transported supported form is carried. -/
lemma carried_spaceMap (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') (A : retainedTripleFineSpace (S := G.T) hG Z) :
    G.Carried Z A.val (spaceMap hG hZX hZZ A).val := by
  classical
  refine ⟨fun z hz μ => spaceMap_apply_X hG hZX hZZ A μ hz, fun μ y hy => ?_, fun μ z hz => space_vanish hG A μ z hz⟩
  by_contra hc
  apply hy
  refine spaceMap_apply_nmem hG hZX hZZ A μ ?_
  rintro ⟨x, ⟨hxZ, -⟩, hxy⟩
  exact hc ⟨x, hxZ, hxy⟩

/-- **The pairing of carried forms** with forms which agree at the sites of `𝐞⁻¹Z` and their images. -/
lemma pair1_carried (a : ℂ) (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {A B : Form1 N (SequenceAverages.N0 G.T)}
    {A' B' : Form1 N (SequenceAverages.N0 G.T')} (hA : G.Carried Z A A')
    (hB : ∀ x ∈ G.T.ef ⁻¹' Z, ∀ μ, B' (G.τ.σ μ) (G.τ.map x) = B μ x) :
    pair1 a A' B' = pair1 a A B := by
  unfold pair1 pair0
  refine (Equiv.sum_comp G.τ.σ _).symm.trans (Finset.sum_congr rfl fun μ _ => ?_)
  refine G.sum_transport hZX (fun x => a ^ 4 * ntr (A μ x * B μ x))
    (fun y => a ^ 4 * ntr (A' (G.τ.σ μ) y * B' (G.τ.σ μ) y))
    (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
  · by_contra hc
    apply hx
    rw [hA.2.2 μ x hc, zero_mul]
    simp [ntr]
  · have h : A' (G.τ.σ μ) y ≠ 0 := by
      intro h0; apply hy; rw [h0, zero_mul]; simp [ntr]
    obtain ⟨z, hz, rfl⟩ := hA.2.1 (G.τ.σ μ) y h
    exact ⟨z, hz, rfl⟩
  · show a ^ 4 * ntr (A' (G.τ.σ μ) (G.τ.map x) * B' (G.τ.σ μ) (G.τ.map x)) = a ^ 4 * ntr (A μ x * B μ x)
    rw [hA.1 x (hZX hx) μ, hB x hx μ]

/-- The configurations agree on the boxes of the radius `4` about the sites of `𝐞⁻¹Z`. -/
def BoxAgree4 (G : WGrid) (Z : Set (Tor (ellT G.T.L G.T.mT))) (V : Config N (SequenceAverages.N0 G.T))
    (V' : Config N (SequenceAverages.N0 G.T')) : Prop :=
  ∀ x ∈ G.T.ef ⁻¹' Z, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ G.X ∧
    ∀ μ, V' (G.τ.σ μ) (G.τ.map (ofs x w)) = V μ (ofs x w)

lemma BoxAgree4.agreeOn {V : Config N (SequenceAverages.N0 G.T)} {V' : Config N (SequenceAverages.N0 G.T')}
    (h : BoxAgree4 G Z V V') (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.T.ef ⁻¹' Z) :
    AgreeP G.τ.σ V V' x (G.τ.map x) 4 :=
  fun v hv μ => by
    rw [← G.map_ofs4 (hZX hx) hv (h x hx v hv).1]
    exact (h x hx v hv).2 μ

/-- Carried forms agree on the boxes of the radius `4` about the sites of `𝐞⁻¹Z`. -/
lemma Carried.fagree {V : Config N (SequenceAverages.N0 G.T)} {V' : Config N (SequenceAverages.N0 G.T')}
    (h : BoxAgree4 G Z V V') (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {A : Form1 N (SequenceAverages.N0 G.T)}
    {A' : Form1 N (SequenceAverages.N0 G.T')} (hA : G.Carried Z A A') {x : Site (SequenceAverages.N0 G.T)}
    (hx : x ∈ G.T.ef ⁻¹' Z) : FAgreeP G.τ.σ A A' x (G.τ.map x) 4 := fun v hv ρ => by
  have hxv := (h x hx v hv).1
  rw [← G.map_ofs4 (hZX hx) hv hxv]
  exact hA.1 _ hxv ρ

/-- **The pairing of a carried form with the Hessian of a carried form.** -/
lemma hess_carried (hG : GG.LieInput) (a : ℂ) (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')} (h : BoxAgree4 G Z V V') {A B : Form1 N (SequenceAverages.N0 G.T)}
    {A' B' : Form1 N (SequenceAverages.N0 G.T')} (hA : G.Carried Z A A') (hB : G.Carried Z B B') :
    pair1 a A' (hessOp a hG V' B') = pair1 a A (hessOp a hG V B) :=
  pair1_carried a hZX hA fun x hx μ =>
    hessOp_agreeP a hG (h.agreeOn hZX hx) ((hB.fagree h hZX hx).mono (by norm_num)) μ (G.eight_lt_N0).1
      (G.eight_lt_N0).2

/-- **The currents agree** at the sites of `𝐞⁻¹Z`. -/
lemma current_carried (hG : GG.LieInput) (a : ℂ) (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')} (h : BoxAgree4 G Z V V') :
    ∀ x ∈ G.T.ef ⁻¹' Z, ∀ μ, current a hG V' (G.τ.σ μ) (G.τ.map x) = current a hG V μ x := fun x hx μ =>
  current_agreeP hG a (h.agreeOn hZX hx) μ

omit [NeZero N] in
lemma expMul_zero_at {n : ℕ} (a : ℂ) (A : Form1 N n) (U : Config N n) {μ : Fin 4} {x : Site n} (h : A μ x = 0) :
    expMul a A U μ x = U μ x := by
  simp [expMul, h]

/-- The difference of the actions as a sum over the sites. -/
lemma action_sub_eq {n : ℕ} [NeZero n] (U₁ U₂ : Config N n) :
    action U₁ - action U₂ = ∑ x, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (if μ < ν then actionTerm U₁ μ ν x - actionTerm U₂ μ ν x else 0) := by
  unfold action
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs <;> simp

omit [NeZero N] in
/-- A term of the action moved by a form vanishing on the links of its plaquette is unchanged. -/
lemma actionTerm_expMul_of {n : ℕ} [NeZero n] (a : ℂ) (A : Form1 N n) (U : Config N n) (μ ν : Fin 4) (y : Site n)
    (h1 : A μ y = 0) (h2 : A ν (y + CoreLean.unit n μ) = 0) (h3 : A μ (y + CoreLean.unit n ν) = 0) (h4 : A ν y = 0) :
    actionTerm (expMul a A U) μ ν y = actionTerm U μ ν y := by
  unfold actionTerm
  rw [plaq_eq, plaq_eq, expMul_zero_at a A U h1, expMul_zero_at a A U h2, expMul_zero_at a A U h3,
    expMul_zero_at a A U h4]

/-- Back from a neighbour: `ofs (y + e_μ) (-e_μ) = y`. -/
lemma ofs_add_unit_neg {n : ℕ} [NeZero n] (y : Site n) (μ : Fin 4) :
    ofs (y + CoreLean.unit n μ) (Pi.single μ (-1)) = y := by
  rw [add_unit_eq_ofs, ofs_ofs, ← Pi.single_add, show (1 : ℤ) + -1 = 0 by norm_num, Pi.single_zero, ofs_zero]

lemma abs_single_neg_le (μ i : Fin 4) : |(Pi.single μ (-1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := by
  by_cases hi : i = μ
  · subst hi; simp
  · simp [Pi.single_apply, hi]

/-- The configurations moved by carried forms agree on the boxes of the radius `3` about the sites within distance
`1` of `𝐞⁻¹Z`. -/
lemma expMul_agreeOn (a : ℂ) {V : Config N (SequenceAverages.N0 G.T)} {V' : Config N (SequenceAverages.N0 G.T')}
    (h : BoxAgree4 G Z V V') {A : Form1 N (SequenceAverages.N0 G.T)} {A' : Form1 N (SequenceAverages.N0 G.T')}
    (hA : G.Carried Z A A') {z : Site (SequenceAverages.N0 G.T)} (hz : z ∈ G.T.ef ⁻¹' Z) {v : Fin 4 → ℤ}
    (hv : ∀ i, |v i| ≤ 1) :
    AgreeP G.τ.σ (expMul a A V) (expMul a A' V') (ofs z v) (G.τ.map (ofs z v)) 3 ∧
      AgreeP G.τ.σ V V' (ofs z v) (G.τ.map (ofs z v)) 3 := by
  have h8a : (2 * 4 : ℤ) < (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := (G.eight_lt_N0).1
  have h8b : (2 * 4 : ℤ) < (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := (G.eight_lt_N0).2
  have hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3) → ofs (ofs z v) w ∈ G.X ∧
      ∀ μ, V' (G.τ.σ μ) (G.τ.map (ofs (ofs z v) w)) = V μ (ofs (ofs z v) w) := fun w hw => by
    rw [ofs_ofs]
    exact h z hz (v + w) (fun i => by
      rw [Pi.add_apply]; exact (abs_add_le _ _).trans (by have := hv i; have := hw i; omega))
  have hyX : ofs z v ∈ G.X := by
    have := (hbox 0 (fun i => by simp)).1; rwa [ofs_zero] at this
  refine ⟨fun w hw μ => ?_, fun w hw μ => by
    rw [← G.map_ofs4 hyX (fun i => (hw i).trans (by norm_num)) (hbox w hw).1]
    exact (hbox w hw).2 μ⟩
  rw [← G.map_ofs4 hyX (fun i => (hw i).trans (by norm_num)) (hbox w hw).1]
  show expU ((Complex.I * a) • A' (G.τ.σ μ) (G.τ.map (ofs (ofs z v) w))) * V' (G.τ.σ μ) (G.τ.map (ofs (ofs z v) w)) =
    expU ((Complex.I * a) • A μ (ofs (ofs z v) w)) * V μ (ofs (ofs z v) w)
  rw [hA.1 _ (hbox w hw).1 μ, (hbox w hw).2 μ]

/-- **The differences of the actions of the moved and the unmoved configurations agree** for carried forms. -/
lemma actionDiff_carried (a : ℂ) (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')} (h : BoxAgree4 G Z V V') {A : Form1 N (SequenceAverages.N0 G.T)}
    {A' : Form1 N (SequenceAverages.N0 G.T')} (hA : G.Carried Z A A') :
    action (expMul a A' V') - action V' = action (expMul a A V) - action V := by
  classical
  rw [action_sub_eq, action_sub_eq]
  set W1 : Set (Site (SequenceAverages.N0 G.T)) :=
    {y | ∃ z ∈ G.T.ef ⁻¹' Z, ∃ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) ∧ y = ofs z v} with hW1
  have hW1X : W1 ⊆ G.X := by
    rintro y ⟨z, hz, v, hv, rfl⟩
    exact (h z hz v (fun i => (hv i).trans (by norm_num))).1
  have h0 : ∀ i, |(0 : Fin 4 → ℤ) i| ≤ 1 := fun i => by simp
  -- a site of `𝐞⁻¹Z` and the sites one step back lie in `W1`
  have hin : ∀ s ∈ G.T.ef ⁻¹' Z, ∀ (w : Fin 4 → ℤ), (∀ i, |w i| ≤ 1) → ofs s w ∈ W1 :=
    fun s hs w hw => ⟨s, hs, w, hw, rfl⟩
  -- their images lie in the image of `W1`
  have hin' : ∀ z ∈ G.T.ef ⁻¹' Z, ∀ (w : Fin 4 → ℤ), (∀ i, |w i| ≤ 1) → ofs (G.τ.map z) w ∈ G.τ.map '' W1 :=
    fun z hz w hw => ⟨ofs z (w ∘ G.τ.σ), hin z hz _ fun i => hw _, 
      (G.map_ofs4 (hZX hz) (w := w ∘ G.τ.σ) (fun i => (hw _).trans (by norm_num))
        (h z hz _ (fun i => (hw _).trans (by norm_num))).1).trans (congrArg (ofs _) (by
          rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]))⟩
  refine G.sum_transport hW1X _ _ (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
  · by_contra hW
    apply hy
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    split_ifs
    · have z1 : A μ y = 0 := hA.2.2 μ y fun hy' => hW (by have := hin y hy' 0 h0; rwa [ofs_zero] at this)
      have z4 : A ν y = 0 := hA.2.2 ν y fun hy' => hW (by have := hin y hy' 0 h0; rwa [ofs_zero] at this)
      have z2 : A ν (y + CoreLean.unit _ μ) = 0 := hA.2.2 ν _ fun hy' => hW (by
        have := hin _ hy' _ (abs_single_neg_le μ); rwa [ofs_add_unit_neg] at this)
      have z3 : A μ (y + CoreLean.unit _ ν) = 0 := hA.2.2 μ _ fun hy' => hW (by
        have := hin _ hy' _ (abs_single_neg_le ν); rwa [ofs_add_unit_neg] at this)
      rw [actionTerm_expMul_of a A V μ ν y z1 z2 z3 z4, sub_self]
    · rfl
  · by_contra hW
    apply hy
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    split_ifs
    · have hz : ∀ (ρ : Fin 4) (s : Site (SequenceAverages.N0 G.T')) (w : Fin 4 → ℤ), (∀ i, |w i| ≤ 1) →
          ofs s w = y → A' ρ s = 0 := fun ρ s w hw hsw => by
        by_contra hne
        obtain ⟨z, hzZ, rfl⟩ := hA.2.1 ρ s hne
        exact hW (hsw ▸ hin' z hzZ w hw)
      have z1 := hz μ y 0 h0 (ofs_zero y)
      have z4 := hz ν y 0 h0 (ofs_zero y)
      have z2 := hz ν _ _ (abs_single_neg_le μ) (ofs_add_unit_neg y μ)
      have z3 := hz μ _ _ (abs_single_neg_le ν) (ofs_add_unit_neg y ν)
      rw [actionTerm_expMul_of a A' V' μ ν y z1 z2 z3 z4, sub_self]
    · rfl
  · obtain ⟨z, hz, v, hv, rfl⟩ := hy
    obtain ⟨h1, h2⟩ := expMul_agreeOn a h hA hz hv
    refine (sum_lt_comp_perm (fun μ ν => actionTerm (expMul a A' V') μ ν (G.τ.map (ofs z v)) -
      actionTerm V' μ ν (G.τ.map (ofs z v))) (fun μ ν => by
        rw [actionTerm_comm (expMul a A' V') μ ν, actionTerm_comm V' μ ν]) G.τ.σ).symm.trans
      (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_)
    split_ifs
    · unfold actionTerm
      rw [plaq_agreeP h1 μ ν, plaq_agreeP h2 μ ν]
    · rfl

/-- **`𝖵₀` of carried forms agrees.** -/
lemma V0_carried (hG : GG.LieInput) (a : ℂ) (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')} (h : BoxAgree4 G Z V V') {A : Form1 N (SequenceAverages.N0 G.T)}
    {A' : Form1 N (SequenceAverages.N0 G.T')} (hA : G.Carried Z A A') :
    V0 a hG V' A' = V0 a hG V A := by
  unfold V0
  rw [actionDiff_carried a hZX h hA, pair1_carried a hZX hA (current_carried hG a hZX h),
    hess_carried hG a hZX h hA hA]

/-- The transported rows of a difference. -/
lemma zRowMap_sub (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (ν ν' : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ) :
    zRowMap (Z' := Z') (ν - ν') = zRowMap (Z' := Z') ν - zRowMap (Z' := Z') ν' := by
  funext c'
  obtain ⟨c, hcc⟩ := rows_surj hZX hZZ c'
  rw [Pi.sub_apply, zRowMap_apply hZX _ c c' hcc, zRowMap_apply hZX _ c c' hcc, zRowMap_apply hZX _ c c' hcc]
  rfl

/-- The projection onto `𝔤^c` commutes with the transport of the rows. -/
lemma piFun_zRowMap (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (ν : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ) :
    piFun hG _ (zRowMap (Z' := Z') ν) = zRowMap (Z' := Z') (piFun hG _ ν) := by
  funext c'
  obtain ⟨c, hcc⟩ := rows_surj hZX hZZ c'
  show piProj hG (zRowMap (Z' := Z') ν c') = zRowMap (Z' := Z') (piFun hG _ ν) c'
  rw [zRowMap_apply hZX _ c c' hcc, zRowMap_apply hZX _ c c' hcc]
  rfl

/-- **The potential of the triple at a transported supported form** (see the module documentation). -/
theorem potential_transport (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')} (h : BoxAgree4 G Z V V')
    (hrow : ∀ c : retainedTripleSetRows (S := G.T) Z, ∃ q, G.CubeOK V V' q ∧ G.NearB q c.val)
    {J : Form1 N (SequenceAverages.N0 G.T)} {J' : Form1 N (SequenceAverages.N0 G.T')}
    (hJ : ∀ x ∈ G.T.ef ⁻¹' Z, ∀ μ, J' (G.τ.σ μ) (G.τ.map x) = J μ x)
    {op : RetainedTripleSetOperators (S := G.T) hG Z} {op' : RetainedTripleSetOperators (S := G.T') hG Z'}
    (hH : ∀ ν, op'.H (zRowMap (Z' := Z') ν) = spaceMap hG hZX hZZ (op.H ν))
    {D : Form1 N (SequenceAverages.N0 G.T) → retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ}
    {D' : Form1 N (SequenceAverages.N0 G.T') → retainedTripleSetRows (S := G.T') Z' → Matrix (Fin N) (Fin N) ℂ}
    (Y : retainedTripleFineSpace (S := G.T) hG Z)
    (hD : D' (spaceMap hG hZX hZZ Y).val = zRowMap (Z' := Z') (D Y.val)) :
    retainedTripleSetPotential (S := G.T') hG Z' V' J' op' D' (spaceMap hG hZX hZZ Y).val =
      retainedTripleSetPotential (S := G.T) hG Z V J op D Y.val := by
  have hLift : ∀ ν, retainedTripleSetLift (S := G.T') hG Z' op' (zRowMap (Z' := Z') ν) =
      (spaceMap hG hZX hZZ (op.H (piFun hG _ ν))).val := fun ν => by
    show (op'.H (piFun hG _ (zRowMap (Z' := Z') ν))).val = _
    rw [piFun_zRowMap hG hZX hZZ, hH]
  have hLc : ∀ ν, G.Carried Z (retainedTripleSetLift (S := G.T) hG Z op ν)
      (retainedTripleSetLift (S := G.T') hG Z' op' (zRowMap (Z' := Z') ν)) := fun ν => by
    rw [hLift]; exact carried_spaceMap hG hZX hZZ _
  have hD3 : D' (spaceMap hG hZX hZZ Y).val - retainedTripleSetQuadratic (S := G.T') Z' V'
      (spaceMap hG hZX hZZ Y).val (spaceMap hG hZX hZZ Y).val =
      zRowMap (Z' := Z') (D Y.val - retainedTripleSetQuadratic (S := G.T) Z V Y.val Y.val) := by
    rw [hD, quadratic_transport hG hZX hZZ hrow Y Y, zRowMap_sub hZX hZZ]
  have hY := carried_spaceMap hG hZX hZZ Y
  unfold retainedTripleSetPotential Vpot
  rw [G.aC_eq]
  simp only
  rw [hD3, hD, pair1_carried _ hZX (hLc _) hJ, hess_carried hG _ hZX h hY (hLc _),
    hess_carried hG _ hZX h (hLc _) (hLc _), V0_carried hG _ hZX h (hY.sub (hLc _))]

end WGrid
end GridMaps
end CoreLean
