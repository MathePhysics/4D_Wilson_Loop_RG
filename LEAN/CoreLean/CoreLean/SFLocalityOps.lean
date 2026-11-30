/-
**The locality of the operators of a wide Dirichlet domain** (BALABAN_CORE.tex, the paragraph after `lem:wide-domain`:
"the operators with a Dirichlet domain `Ω_D` other than the torus are formed from the values of the configuration on
the bonds" near `Ω_D`): two configurations which agree on the bonds whose first end lies within the distance `1` of
`Ω_D` have the same `G'`, block inverse on `𝐁_D`, `P_D`, `R_D`, and `G_D`, and the same compressions of `Δ'_𝖺` and
`Δ_{𝖺,D}`. The averages `Q'`, `Q` read the configuration on their cones, which lie in `Ω_D` (`SFLocalityGeom`); `D_U`,
`D^*_U` at the sites and bonds of `Ω_D` read the bonds based at the sites of `Ω_D` and at their backward neighbours; the
Hessian at a bond of `Ω_D` reads the plaquettes through it; the compressed inverse depends on `PTP` only.

* `cinv_congr`, `cfgX_agree`;
* `Qpseq_local'`, `Qseq_local'`, `QpseqStar_local`, `QseqStar_local`, `constraintOp_local`, `constraintOp0_local`;
* `DeltaP_local`, `Gp_local`, `Mop_local`, `blockInvD_local`, `PsD_local`, `RsD_local`;
* `hessTermBil_congr`, `hessTermBil_zero`, `hessOp'_congr`, `hess_local` (the Hessian at a bond reads the plaquettes
  through it), `Ds1_piF1_local`, `piF1_D0_local`, `DeltaAD_local`, `GsD_local`;
* **`ops_local`**, **`ops_truncD`**.
-/
import CoreLean.SFLocalityGeom

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal
  MultiscaleAverages AverageHolo RelativeAverage LatticePaths RegularAverages BlockPaths AxialStraightLattice
  AxialReference SFLocality SequenceOperators CompressedInverse

variable (S : SeqDom) {N : ℕ}

set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The compressed inverse depends on `PT` only. -/
lemma cinv_congr {V : Type*} [AddCommGroup V] [Module ℂ V] {P T T' : Module.End ℂ V} (h : P * T = P * T') :
    cinv P T = cinv P T' := by
  unfold cinv ckern; rw [h]

/-- The compressed inverse depends on `PTP` only. -/
lemma cinv_congr' {V : Type*} [AddCommGroup V] [Module ℂ V] {P T T' : Module.End ℂ V} (h : P * T * P = P * T' * P) :
    cinv P T = cinv P T' := by
  unfold cinv ckern; rw [h]

lemma cfgX_agree {n : ℕ} [NeZero n] {X X' : Fin 4 → Site n → Mat} {μ : Fin 4} {x : Site n} (h : X μ x = X' μ x) :
    cfgX X μ x = cfgX X' μ x := by
  simp only [cfgX, h]

variable {S}

/-- **`Q'` is local**: it depends on the configuration only on the bonds of `Ω_D` (a wide `Ω_D`). -/
theorem Qpseq_local' (hRM : 2 * (S.L : ℝ) ≤ RMS)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    {ΩD : Set (Site NF)} (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩD) (hW : WideDom S ΩD) {U U' : Config N NF}
    (hUU : ∀ μ x, x ∈ ΩD → x + unit _ μ ∈ ΩD → U μ x = U' μ x) :
    Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U' := by
  classical
  refine LinearMap.ext fun lam => funext fun y => ?_
  rw [Qpseq_apply, Qpseq_apply]
  obtain ⟨⟨j, t⟩, hjk, ⟨hΩ, hTL⟩, hn'⟩ := y
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  obtain ⟨yf, rfl⟩ : t ∈ Set.range (Lattices.emb (N := SequenceAverages.N0 S) S.L S.k S.mT) := by
    rw [range_emb S.Lpos (SequenceAverages.N0_eq S)]; exact T_zero_of_mem S hTL
  have hlat : InLat S.L j yf := (inLat_iff S.Lpos (SequenceAverages.N0_eq S) yf).2 hTL
  have hsc : jj yf = j := by
    have h1 : j ≤ jj yf := ((S.toDomSeq).mem_iff yf j).1 (S.mem_toDomSeq_Ω.2 hΩ)
    have h2 : ¬ (j + 1 ≤ jj yf) := fun h => hn' (S.mem_toDomSeq_Ω.1 (((S.toDomSeq).mem_iff yf (j + 1)).2 h))
    omega
  have hy : yf ∈ detB S.toDomSeq := (mem_detB_iff_inLat S yf).2 (by rw [hsc]; exact hlat)
  show SequenceOperators.Qpcomp _ _ _ _ _ U j lam (SequenceAverages.crd S j (S.ef yf)) =
    SequenceOperators.Qpcomp _ _ _ _ _ U' j lam (SequenceAverages.crd S j (S.ef yf))
  subst hsc
  exact Qpcomp_local hn U U' lam _ _
    (ConeP_mono (fun κ z hz => hUU κ z hz.1 hz.2) _ _ (coneP_detB S hRM hn hD hW hy hj))

/-- **`Q` is local**: it depends on the configuration only on the bonds of `Ω_D` (a wide `Ω_D`). -/
theorem Qseq_local' (hRM : 2 * (S.L : ℝ) ≤ RMS)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    {ΩD : Set (Site NF)} (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩD) (hW : WideDom S ΩD) {U U' : Config N NF}
    (hUU : ∀ μ x, x ∈ ΩD → x + unit _ μ ∈ ΩD → U μ x = U' μ x) :
    SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U =
      SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U' := by
  classical
  refine LinearMap.ext fun A => funext fun c => ?_
  rw [SequenceAverages.Qseq_apply, SequenceAverages.Qseq_apply]
  obtain ⟨⟨j, t, κ0⟩, hcb⟩ := c
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  obtain ⟨hjk, ht, hend, hn1, hn2⟩ := hcb
  obtain ⟨yf, rfl⟩ : t ∈ Set.range (Lattices.emb (N := SequenceAverages.N0 S) S.L S.k S.mT) := by
    rw [range_emb S.Lpos (SequenceAverages.N0_eq S)]; exact T_zero_of_mem S ht
  have hlat : InLat S.L j yf := (inLat_iff S.Lpos (SequenceAverages.N0_eq S) yf).2 ht
  have hq : (j, yf, κ0) ∈ QB S := by
    simp only [QB, mem_filter, mem_product, mem_range, mem_univ, true_and]
    refine ⟨⟨Nat.lt_succ_of_le hjk, trivial⟩, hlat, ht, ?_, hn1, ?_⟩ <;> rw [bend_eq_step] <;> assumption
  exact Qcomp_local hn U U' A _ _ _
    (ConeB_mono (fun κ z hz => hUU κ z hz.1 hz.2) _ _ _ (coneB_QB S hRM hn hD hW hq hj))

variable {U U' : Config N NF}

lemma QpseqStar_local (hQp : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U =
    Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U') :
    QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U = QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U' := by
  unfold QpseqStar; rw [hQp]

lemma QseqStar_local (hQ : SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U =
    SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U') :
    SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U =
      SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U' := by
  unfold SequenceAverages.QseqStar; rw [hQ]

lemma constraintOp0_local (hQp : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U =
    Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U') (aa : ℝ) :
    constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) U aa =
      constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) U' aa := by
  unfold constraintOp0; rw [hQp, QpseqStar_local hQp]

lemma constraintOp_local (hQ : SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U =
    SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U') (aa : ℂ) :
    SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U aa =
      SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U' aa := by
  unfold SequenceAverages.constraintOp; rw [hQ, QseqStar_local hQ]

lemma sub_unit_mem_nearD {ΩD : Set (Site NF)} {x : Site NF} (hx : x ∈ ΩD) (μ : Fin 4) :
    x - unit _ μ ∈ nearD S ΩD := ⟨x, hx, dinf_sub_unit x μ⟩

/-- `D^*_UD_U` at the sites of `Ω_D` reads the bonds based at these sites and at their backward neighbours. -/
lemma Ds1D0_local {ΩD : Set (Site NF)} (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x) (a : ℂ)
    (f : Site NF → Mat) {x : Site NF} (hx : x ∈ ΩD) : Ds1 a U (D0 a U f) x = Ds1 a U' (D0 a U' f) x := by
  unfold Ds1
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h1 := hUU μ x (mem_nearD_of_mem hx)
  have h2 := hUU μ (x - unit _ μ) (sub_unit_mem_nearD hx μ)
  simp only [Dbw, D0, Dfw, Config.val, Bool.false_eq_true, if_false, h1, h2]

set_option maxHeartbeats 1600000 in
/-- **The compression of `Δ'_𝖺` is local.** -/
theorem DeltaP_local {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) {ΩD : Set (Site NF)}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x)
    (hQp : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U')
    (aa : ℝ) :
    piF0 hG ΩD * DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U aa =
      piF0 hG ΩD * DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U' aa := by
  refine LinearMap.ext fun f => ?_
  have e : ∀ W : Config N NF, DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) W aa f =
      Ds1 ((SequenceAverages.a0 S : ℝ) : ℂ) W (D0 ((SequenceAverages.a0 S : ℝ) : ℂ) W f) +
        constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) W aa f := fun W => rfl
  show piF0 hG ΩD (DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U aa f) =
    piF0 hG ΩD (DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U' aa f)
  have hD : piF0 hG ΩD (Ds1 ((SequenceAverages.a0 S : ℝ) : ℂ) U (D0 ((SequenceAverages.a0 S : ℝ) : ℂ) U f)) =
      piF0 hG ΩD (Ds1 ((SequenceAverages.a0 S : ℝ) : ℂ) U' (D0 ((SequenceAverages.a0 S : ℝ) : ℂ) U' f)) := by
    funext x
    show ΩD.indicator (fun x => piProj hG (Ds1 ((SequenceAverages.a0 S : ℝ) : ℂ) U
        (D0 ((SequenceAverages.a0 S : ℝ) : ℂ) U f) x)) x =
      ΩD.indicator (fun x => piProj hG (Ds1 ((SequenceAverages.a0 S : ℝ) : ℂ) U'
        (D0 ((SequenceAverages.a0 S : ℝ) : ℂ) U' f) x)) x
    by_cases hx : x ∈ ΩD
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Ds1D0_local hUU _ f hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  rw [e U, e U', constraintOp0_local hQp, map_add, map_add, hD]

theorem Gp_local {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) {ΩD : Set (Site NF)}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x)
    (hQp : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U')
    (aa : ℝ) :
    Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD = Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U' aa ΩD :=
  cinv_congr (DeltaP_local hG hUU hQp aa)

theorem Mop_local {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) {ΩD : Set (Site NF)}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x)
    (hQp : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U')
    (aa : ℝ) :
    Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD) (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U) =
      Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U' aa ΩD)
        (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U') (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U') := by
  rw [Gp_local hG hUU hQp aa, QpseqStar_local hQp, hQp]

theorem blockInvD_local {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) {ΩD : Set (Site NF)}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x)
    (hQp : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U')
    (aa : ℝ) :
    blockInvD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD =
      blockInvD S hG (fun _ => True) (fun W => LogM (W : Mat)) U' aa ΩD := by
  unfold blockInvD; rw [Mop_local hG hUU hQp aa]

theorem PsD_local {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) {ΩD : Set (Site NF)}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x)
    (hQp : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U')
    (aa : ℝ) :
    PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD = PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U' aa ΩD := by
  unfold PsD; rw [Gp_local hG hUU hQp aa, QpseqStar_local hQp, hQp]

theorem RsD_local {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) {ΩD : Set (Site NF)}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x)
    (hQp : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U')
    (aa : ℝ) :
    RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD = RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U' aa ΩD := by
  unfold RsD; rw [Gp_local hG hUU hQp aa, QpseqStar_local hQp, hQp]

/-! ### The Hessian -/

/-- The term of a plaquette of the Hessian form reads the configuration on the four bonds of the plaquette. -/
lemma hessTermBil_congr {n : ℕ} [NeZero n] (a : ℂ) (A B : Fin 4 → Site n → Mat) {V V' : Config N n} {μ ν : Fin 4}
    {x : Site n} (h1 : V μ x = V' μ x) (h2 : V ν (x + unit n μ) = V' ν (x + unit n μ))
    (h3 : V μ (x + unit n ν) = V' μ (x + unit n ν)) (h4 : V ν x = V' ν x) :
    hessTermBil a A B V μ ν x = hessTermBil a A B V' μ ν x := by
  simp only [hessTermBil, D1, Dfw, pexp, plaq_eq, h1, h2, h3, h4]

/-- The term of a plaquette vanishes if `B` vanishes on its four bonds. -/
lemma hessTermBil_zero {n : ℕ} [NeZero n] (a : ℂ) (A B : Fin 4 → Site n → Mat) (V : Config N n) {μ ν : Fin 4}
    {x : Site n} (h1 : B μ x = 0) (h2 : B ν (x + unit n μ) = 0) (h3 : B μ (x + unit n ν) = 0) (h4 : B ν x = 0) :
    hessTermBil a A B V μ ν x = 0 := by
  have hAd : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, Ad W (0 : Mat) = 0 := fun W => by simp [Ad]
  have hD : D1 a V B μ ν x = 0 := by simp [D1, Dfw, h1, h2, h3, h4, hAd]
  have hp : pexp B V μ ν x = 0 := by
    funext i; fin_cases i <;> simp [pexp, h1, h2, h3, h4, hAd]
  have hc : ∀ P : Fin 4 → Mat, commPBil P 0 = 0 := fun P => by
    simp [commPBil, brk, plaqPairs]
  simp [hessTermBil, hD, hp, hc, ntr]

lemma single_single_apply {n : ℕ} [NeZero n] (κ : Fin 4) (y : Site n) (Z : Mat) (ρ : Fin 4) (z : Site n) :
    (Pi.single κ (Pi.single y Z : Site n → Mat) : Fin 4 → Site n → Mat) ρ z = if ρ = κ ∧ z = y then Z else 0 := by
  by_cases h1 : ρ = κ
  · subst h1; by_cases h2 : z = y
    · subst h2; simp
    · simp [h2, Pi.single_eq_of_ne h2]
  · simp [h1, Pi.single_eq_of_ne h1]

/-- **The commutator part of the Hessian at a bond reads the plaquettes through the bond.** -/
lemma hessOp'_congr {n : ℕ} [NeZero n] [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (a : ℂ) (A : Fin 4 → Site n → Mat)
    {V V' : Config N n} (κ : Fin 4) (y : Site n)
    (hV : ∀ μ ν x, ((μ = κ ∧ x = y) ∨ (ν = κ ∧ x + unit n μ = y) ∨ (μ = κ ∧ x + unit n ν = y) ∨ (ν = κ ∧ x = y)) →
      V μ x = V' μ x ∧ V ν (x + unit n μ) = V' ν (x + unit n μ) ∧ V μ (x + unit n ν) = V' μ (x + unit n ν) ∧
        V ν x = V' ν x) :
    hessOp' a hG V A κ y = hessOp' a hG V' A κ y := by
  have hL : (hessBilL a A V).comp ((LinearMap.single ℂ (fun _ : Fin 4 => Site n → Mat) κ).comp
      ((LinearMap.single ℂ (fun _ : Site n => Mat) y).comp (GaugeGroup.lieCSubmodule hG).subtype)) =
      (hessBilL a A V').comp ((LinearMap.single ℂ (fun _ : Fin 4 => Site n → Mat) κ).comp
      ((LinearMap.single ℂ (fun _ : Site n => Mat) y).comp (GaugeGroup.lieCSubmodule hG).subtype)) := by
    refine LinearMap.ext fun Z => ?_
    show hessBil a A _ V = hessBil a A _ V'
    unfold hessBil
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    split_ifs with hμν
    · by_cases hc : (μ = κ ∧ x = y) ∨ (ν = κ ∧ x + unit n μ = y) ∨ (μ = κ ∧ x + unit n ν = y) ∨ (ν = κ ∧ x = y)
      · obtain ⟨h1, h2, h3, h4⟩ := hV μ ν x hc
        exact hessTermBil_congr a A _ h1 h2 h3 h4
      · push Not at hc
        obtain ⟨c1, c2, c3, c4⟩ := hc
        have z1 : ∀ ρ z, (ρ = κ → z ≠ y) → ((LinearMap.single ℂ (fun _ : Fin 4 => Site n → Mat) κ ∘ₗ
            LinearMap.single ℂ (fun _ : Site n => Mat) y ∘ₗ (GaugeGroup.lieCSubmodule hG).subtype) Z) ρ z = 0 :=
          fun ρ z h => by
            show (Pi.single κ (Pi.single y (Z : Mat) : Site n → Mat) : Fin 4 → Site n → Mat) ρ z = 0
            rw [single_single_apply]
            exact if_neg fun ⟨e1, e2⟩ => h e1 e2
        rw [hessTermBil_zero a A _ V (z1 _ _ c1) (z1 _ _ c2) (z1 _ _ c3) (z1 _ _ c4),
          hessTermBil_zero a A _ V' (z1 _ _ c1) (z1 _ _ c2) (z1 _ _ c3) (z1 _ _ c4)]
    · rfl
  unfold hessOp'
  rw [hL]

lemma near_of_le {ΩD : Set (Site NF)} {w y : Site NF} (hy : y ∈ ΩD) (h : dinf w y ≤ 1) : w ∈ nearD S ΩD :=
  ⟨y, hy, h⟩

set_option maxHeartbeats 3200000 in
/-- **The Hessian compressed onto the bonds of `Ω_D` is local.** -/
theorem hess_local {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) {ΩD : Set (Site NF)} {U U' : Config N NF}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x) (a : ℂ) (ha : a ≠ 0) (A : Fin 4 → Site NF → Mat) :
    piF1 hG ΩD (hessLin a hG ha U A) = piF1 hG ΩD (hessLin a hG ha U' A) := by
  classical
  have key : ∀ κ y, y ∈ bondsOf ΩD κ → hessOp a hG U A κ y = hessOp a hG U' A κ y := by
    intro κ y hb
    obtain ⟨hy, hy'⟩ := hb
    -- the near sites
    have nY : ∀ w, dinf w y ≤ 1 → w ∈ nearD S ΩD := fun w h => near_of_le hy h
    have nY' : ∀ w, dinf w (y + unit _ κ) ≤ 1 → w ∈ nearD S ΩD := fun w h => near_of_le hy' h
    have hDs : Ds2 a U (D1 a U A) κ y = Ds2 a U' (D1 a U' A) κ y := by
      unfold Ds2
      refine Finset.sum_congr rfl fun ν _ => ?_
      split_ifs
      · have e1 := hUU ν (y - unit _ ν) (nY _ (dinf_sub_unit y ν))
        have e2 := hUU κ (y - unit _ ν) (nY _ (dinf_sub_unit y ν))
        have e3 := hUU ν y (mem_nearD_of_mem hy)
        have e4 := hUU κ y (mem_nearD_of_mem hy)
        simp only [Dbw, D1, Dfw, Config.val, Bool.false_eq_true, if_false, e1, e2, e3, e4]
      · rfl
    have hH : hessOp' a hG U A κ y = hessOp' a hG U' A κ y := by
      refine hessOp'_congr hG a A κ y fun μ ν x hc => ?_
      have hdist : ∀ w, (dinf w y ≤ 1 ∨ dinf w (y + unit _ κ) ≤ 1) → U μ w = U' μ w ∧ U ν w = U' ν w :=
        fun w hw => by
          have hn : w ∈ nearD S ΩD := hw.elim (nY w) (nY' w)
          exact ⟨hUU μ w hn, hUU ν w hn⟩
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, rfl⟩
      · -- `(μ, x) = (κ, y)`
        refine ⟨(hdist x (Or.inl (by rw [dinf_self'']; omega))).1,
          (hdist _ (Or.inr (by rw [dinf_self'']; omega))).2, (hdist _ (Or.inl (dinf_add_unit x ν))).1,
          (hdist x (Or.inl (by rw [dinf_self'']; omega))).2⟩
      · -- `(ν, x + e_μ) = (κ, y)`
        have hx' : x = y - unit _ μ := by rw [← hx]; abel
        have hxν : x + unit _ ν = y + unit _ ν - unit _ μ := by rw [hx']; abel
        refine ⟨(hdist x (Or.inl (by rw [hx']; exact dinf_sub_unit y μ))).1,
          (hdist _ (Or.inl (by rw [hx, dinf_self'']; omega))).2,
          (hdist _ (Or.inr (by rw [hxν]; exact dinf_sub_unit _ μ))).1,
          (hdist x (Or.inl (by rw [hx']; exact dinf_sub_unit y μ))).2⟩
      · -- `(μ, x + e_ν) = (κ, y)`
        have hx' : x = y - unit _ ν := by rw [← hx]; abel
        have hxμ : x + unit _ μ = y + unit _ μ - unit _ ν := by rw [hx']; abel
        refine ⟨(hdist x (Or.inl (by rw [hx']; exact dinf_sub_unit y ν))).1,
          (hdist _ (Or.inr (by rw [hxμ]; exact dinf_sub_unit _ ν))).2,
          (hdist _ (Or.inl (by rw [hx, dinf_self'']; omega))).1,
          (hdist x (Or.inl (by rw [hx']; exact dinf_sub_unit y ν))).2⟩
      · -- `(ν, x) = (κ, y)`
        refine ⟨(hdist x (Or.inl (by rw [dinf_self'']; omega))).1, (hdist _ (Or.inl (dinf_add_unit x μ))).2,
          (hdist _ (Or.inr (by rw [dinf_self'']; omega))).1, (hdist x (Or.inl (by rw [dinf_self'']; omega))).2⟩
    show Ds2 a U (D1 a U A) κ y + hessOp' a hG U A κ y = Ds2 a U' (D1 a U' A) κ y + hessOp' a hG U' A κ y
    rw [hDs, hH]
  funext κ y
  have e : ∀ W : Config N NF, piF1 hG ΩD (hessLin a hG ha W A) κ y =
      (bondsOf ΩD κ).indicator (fun x => piProj hG (hessOp a hG W A κ x)) y := fun W => rfl
  rw [e U, e U']
  by_cases hb : y ∈ bondsOf ΩD κ
  · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb, key κ y hb]
  · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb]

/-! ### `Δ_{𝖺,D}` and `G_D` -/

/-- `D^*_U` of a `1`-form on the bonds of `Ω_D` reads the bonds of `Ω_D` only. -/
lemma Ds1_piF1_local {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) {ΩD : Set (Site NF)} {U U' : Config N NF}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x) (a : ℂ) (J : Fin 4 → Site NF → Mat) :
    Ds1 a U (piF1 hG ΩD J) = Ds1 a U' (piF1 hG ΩD J) := by
  classical
  funext x
  unfold Ds1
  refine Finset.sum_congr rfl fun μ _ => ?_
  have e : ∀ z, piF1 hG ΩD J μ z = (bondsOf ΩD μ).indicator (fun x => piProj hG (J μ x)) z := fun z => rfl
  by_cases hb : x - unit _ μ ∈ bondsOf ΩD μ
  · have h := hUU μ (x - unit _ μ) (mem_nearD_of_mem hb.1)
    simp only [Dbw, Config.val, Bool.false_eq_true, if_false, h]
  · have h0 : piF1 hG ΩD J μ (x - unit _ μ) = 0 := by rw [e]; exact Set.indicator_of_notMem hb _
    have hAd : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, Ad W (0 : Mat) = 0 := fun W => by simp [Ad]
    simp only [Dbw, h0, hAd]

/-- `D_U` at the bonds of `Ω_D` reads the bonds of `Ω_D` only. -/
lemma piF1_D0_local {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) {ΩD : Set (Site NF)} {U U' : Config N NF}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x) (a : ℂ) (g : Site NF → Mat) :
    piF1 hG ΩD (D0 a U g) = piF1 hG ΩD (D0 a U' g) := by
  classical
  funext μ x
  have e : ∀ B : Fin 4 → Site NF → Mat, piF1 hG ΩD B μ x =
      (bondsOf ΩD μ).indicator (fun x => piProj hG (B μ x)) x := fun B => rfl
  rw [e, e]
  by_cases hb : x ∈ bondsOf ΩD μ
  · have h := hUU μ x (mem_nearD_of_mem hb.1)
    rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]
    simp only [D0, Dfw, h]
  · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb]

set_option maxHeartbeats 3200000 in
/-- **The compression of `Δ_{𝖺,D}` is local.** -/
theorem DeltaAD_local {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) {ΩD : Set (Site NF)} {U U' : Config N NF}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x)
    (hQp : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U')
    (hQ : SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U =
      SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U')
    (aa : ℝ) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    piF1 hG ΩD * DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD ha * piF1 hG ΩD =
      piF1 hG ΩD * DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U' aa ΩD ha * piF1 hG ΩD := by
  refine LinearMap.ext fun J => ?_
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have e : ∀ W : Config N NF, DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) W aa ΩD ha (piF1 hG ΩD J) =
      hessLin a hG ha W (piF1 hG ΩD J) +
        D0 a W (RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) W aa ΩD (Ds1 a W (piF1 hG ΩD J))) +
        SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) W (aa : ℂ) (piF1 hG ΩD J) :=
    fun W => rfl
  show piF1 hG ΩD (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD ha (piF1 hG ΩD J)) =
    piF1 hG ΩD (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U' aa ΩD ha (piF1 hG ΩD J))
  rw [e U, e U', map_add, map_add, map_add, map_add, hess_local hG hUU a ha, Ds1_piF1_local hG hUU a J,
    RsD_local hG hUU hQp aa, piF1_D0_local hG hUU a, constraintOp_local hQ]

theorem GsD_local {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) {ΩD : Set (Site NF)} {U U' : Config N NF}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x)
    (hQp : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U')
    (hQ : SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U =
      SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U')
    (aa : ℝ) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD ha =
      GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U' aa ΩD ha :=
  cinv_congr' (DeltaAD_local hG hUU hQp hQ aa ha)

/-! ### The operators of a wide Dirichlet domain are local -/

/-- **The locality of the operators of a wide Dirichlet domain**: two fields which agree on the bonds whose first end
lies within the distance `1` of `Ω_D` give the same `G'`, block inverse on `𝐁_D`, `P_D`, `R_D`, and `G_D`, and the
same compressions of `Δ'_𝖺` and `Δ_{𝖺,D}`. -/
theorem ops_local (hRM : 2 * (S.L : ℝ) ≤ RMS)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    {ΩD : Set (Site NF)} (hW : WideDom S ΩD) {G : GaugeGroup N} [NeZero N] (hG : G.LieInput)
    {X X' : Fin 4 → Site NF → Mat} (hXX : ∀ μ x, x ∈ nearD S ΩD → X μ x = X' μ x) (aa : ℝ)
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD =
        Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') aa ΩD ∧
      blockInvD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD =
        blockInvD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') aa ΩD ∧
      PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD =
        PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') aa ΩD ∧
      RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD =
        RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') aa ΩD ∧
      GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD ha =
        GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') aa ΩD ha ∧
      piF0 hG ΩD * DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa =
        piF0 hG ΩD * DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') aa ∧
      piF1 hG ΩD * DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD ha * piF1 hG ΩD =
        piF1 hG ΩD * DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') aa ΩD ha * piF1 hG ΩD := by
  have hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩD := fun x hx => hW x x hx (by rw [dinf_self'']; omega)
  have hUU : ∀ μ x, x ∈ nearD S ΩD → cfgX X μ x = cfgX X' μ x := fun μ x hx => cfgX_agree (hXX μ x hx)
  have hUD : ∀ μ x, x ∈ ΩD → x + unit _ μ ∈ ΩD → cfgX X μ x = cfgX X' μ x := fun μ x hx _ =>
    hUU μ x (mem_nearD_of_mem hx)
  have hQp := Qpseq_local' hRM hn hD hW hUD
  have hQ := Qseq_local' hRM hn hD hW hUD
  exact ⟨Gp_local hG hUU hQp aa, blockInvD_local hG hUU hQp aa, PsD_local hG hUU hQp aa, RsD_local hG hUU hQp aa,
    GsD_local hG hUU hQp hQ aa ha, DeltaP_local hG hUU hQp aa, DeltaAD_local hG hUU hQp hQ aa ha⟩

/-- **The operators at a field are those at its truncation** (`truncD`): the theorems `*_sfL`, `*_sfG`, stated at
`truncD Ω_D X`, are statements about the operators at `X` itself. -/
theorem ops_truncD (hRM : 2 * (S.L : ℝ) ≤ RMS)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    {ΩD : Set (Site NF)} (hW : WideDom S ΩD) {G : GaugeGroup N} [NeZero N] (hG : G.LieInput)
    (X : Fin 4 → Site NF → Mat) (aa : ℝ) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD =
        Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX (truncD S ΩD X)) aa ΩD ∧
      blockInvD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD =
        blockInvD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX (truncD S ΩD X)) aa ΩD ∧
      PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD =
        PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX (truncD S ΩD X)) aa ΩD ∧
      RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD =
        RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX (truncD S ΩD X)) aa ΩD ∧
      GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD ha =
        GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX (truncD S ΩD X)) aa ΩD ha ∧
      piF0 hG ΩD * DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa =
        piF0 hG ΩD * DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX (truncD S ΩD X)) aa ∧
      piF1 hG ΩD * DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD ha * piF1 hG ΩD =
        piF1 hG ΩD * DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX (truncD S ΩD X)) aa ΩD ha *
          piF1 hG ΩD :=
  ops_local hRM hn hW hG (fun μ x hx => (truncD_of_mem hx).symm) aa ha

end SFBounds
end CoreLean

end
