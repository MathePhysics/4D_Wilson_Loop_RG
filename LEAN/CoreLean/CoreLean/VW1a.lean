import CoreLean.DW3

/-! # `lem:vertex-walks`: the local domains `𝔔^γ_v`

BALABAN_CORE.tex, `lem:vertex-walks` (l. 10173–10176) and "the local domains" of its proof (l. 10187). `𝔔^γ_v(□)` is the
set of the quadruples on `□̃⁹` whose pair `(𝐔, 0)` lies in `𝔔_u(□)` and whose second entry satisfies
`a_j²(‖K‖_{∞,□̃⁹} + [K]_{β;□̃⁹}) + a_j²(‖ψ‖_{∞,□̃⁹} + [ψ]_{β;□̃⁹}) + a_j³‖p‖_{∞,□̃⁹} < γ`. A quadruple on `□̃⁹` has `K` on
the plaquettes, `p` on the bonds and the transports on the paths of `□̃⁹`; `QvT` reads them there (`plaqIn`, `bondIn`,
`pathIn`), which makes the membership depend on the quadruple on `□̃⁹` only (FINDINGS 9 Dec 2026, 02:21: `Qv` reads `K`
and `p` also on the plaquettes and bonds leaving `□̃⁹`). The suprema are suprema of images of finite index sets
(`supIn`, `holdIn`), so that, for a fixed gauge field, the condition is a strict inequality between continuous
functions of `(A', K, ψ, p)` up to `ε` (`sSup_image_ev_le`), and `𝔔^γ_v(□)` is open (`qvT_localDomains`).
* `plaqIn`, `bondIn`, `siteIn`, `pathIn`, `supIn`, `holdIn`, `vxSize`, `QvT`; `sSup_image_ev_le`, `vxSize_congr`,
  `qvT_localDomains`, `QvT_sub_Qu`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity Transports

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The plaquette `(x; e_μ, e_ν)` lies in `X`. -/
def plaqIn (X : Set Fine) (i : Fin 4 × Fin 4) (x : Fine) : Prop :=
  x ∈ X ∧ x + unit _ i.1 ∈ X ∧ x + unit _ i.2 ∈ X ∧ x + unit _ i.1 + unit _ i.2 ∈ X

/-- The bond `(x, x + e_μ)` lies in `X`. -/
def bondIn (X : Set Fine) (μ : Fin 4) (x : Fine) : Prop := x ∈ X ∧ x + unit _ μ ∈ X

/-- The site `x` lies in `X`. -/
def siteIn (X : Set Fine) (_ : Unit) (x : Fine) : Prop := x ∈ X

/-- The bonds of the path `γ` lie in `X`. -/
def pathIn (X : Set Fine) (γ : List (Bond (SequenceAverages.N0 S))) : Prop := ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X

/-- `‖f‖_{∞,P}`: the supremum of the norms of the components at the places with the property `P`. -/
def supIn {ι : Type*} (f : ι → Fine → Mat) (P : ι → Fine → Prop) : ℝ :=
  sSup ((fun a : ι × Fine => ‖f a.1 a.2‖) '' {a | P a.1 a.2})

/-- The index set of the Hölder quotients at scale `j` of the components at the places with the property `P`, along
the shortest paths in `X`. -/
def holdIdx {ι : Type*} (j : ℕ) (P : ι → Fine → Prop) (X : Set Fine) :
    Set (ι × Fine × Fine × List (Bond (SequenceAverages.N0 S))) :=
  {a | P a.1 a.2.1 ∧ P a.1 a.2.2.1 ∧ a.2.1 ≠ a.2.2.1 ∧ Blocks.d1 a.2.1 a.2.2.1 ≤ S.L ^ j ∧
    IsShortest a.2.1 a.2.2.1 a.2.2.2 ∧ pathIn X a.2.2.2}

/-- The Hölder quotient of `eq:holder` at an index. -/
def holdTerm {ι : Type*} (j : ℕ) (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (f : ι → Fine → Mat)
    (a : ι × Fine × Fine × List (Bond (SequenceAverages.N0 S))) : ℝ :=
  ((Blocks.d1 a.2.1 a.2.2.1 : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (U.hol a.2.2.2) (f a.1 a.2.2.1) - f a.1 a.2.1‖

/-- `[f]_{β;P}` at scale `j`, along the shortest paths in `X`. -/
def holdIn {ι : Type*} (j : ℕ) (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (f : ι → Fine → Mat)
    (P : ι → Fine → Prop) (X : Set Fine) : ℝ :=
  sSup (holdTerm j U β f '' holdIdx j P X)

/-- The size of the second entry on `□̃⁹` in the condition of `𝔔^γ_v(□)`. -/
def vxSize (q : Cube S hM hR) (β : ℝ) (Φ : Quad S N) : ℝ :=
  sp S.L S.k q.1 ^ 2 * (supIn (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl q 9)) +
      holdIn q.1 Φ.U β (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl q 9)) (enl q 9)) +
    sp S.L S.k q.1 ^ 2 * (supIn (fun _ : Unit => Φ.ψ) (siteIn (enl q 9)) +
      holdIn q.1 Φ.U β (fun _ : Unit => Φ.ψ) (siteIn (enl q 9)) (enl q 9)) +
    sp S.L S.k q.1 ^ 3 * supIn Φ.p (bondIn (enl q 9))

/-- **`𝔔^γ_v`** (`lem:vertex-walks`), on the quadruples on `□̃⁹`. -/
def QvT (G : GaugeGroup N) (ccube γ β : ℝ) : DomFamily (S := S) (hM := hM) (hR := hR) (N := N) := fun q r =>
  if r = 0 then {Φ | Φ ∈ QSmall G ccube 9 q ∧ vxSize q β Φ < γ} else Set.univ

/-- **The supremum of a finite family of functions continuous at `v₀`** stays below its value at `v₀` plus `ε` near
`v₀`. -/
lemma sSup_image_ev_le {α V : Type*} [TopologicalSpace V] {I : Set α} (hI : I.Finite) (g : V → α → ℝ) {v₀ : V}
    (hg : ∀ a ∈ I, ContinuousAt (fun v => g v a) v₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 v₀, sSup (g v '' I) ≤ sSup (g v₀ '' I) + ε := by
  have h1 : ∀ᶠ v in 𝓝 v₀, ∀ a ∈ I, g v a < g v₀ a + ε :=
    (hI.eventually_all).2 fun a ha => (hg a ha).eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [h1] with v hv
  rcases I.eq_empty_or_nonempty with h | h
  · simp only [h, Set.image_empty, Real.sSup_empty]
    linarith
  · refine csSup_le (h.image _) ?_
    rintro t ⟨a, ha, rfl⟩
    have := le_csSup ((hI.image (g v₀)).bddAbove) ⟨a, ha, rfl⟩
    linarith [hv a ha]

lemma supIn_idx_finite {ι : Type*} [Finite ι] (P : ι → Fine → Prop) : {a : ι × Fine | P a.1 a.2}.Finite :=
  Set.toFinite _

lemma holdIdx_finite {ι : Type*} [Finite ι] (j : ℕ) (P : ι → Fine → Prop) (X : Set Fine) :
    (holdIdx (S := S) j P X).Finite := by
  refine ((Set.finite_univ (α := ι)).prod ((Set.finite_univ (α := Fine)).prod
    ((Set.finite_univ (α := Fine)).prod (List.finite_length_le (Bond (SequenceAverages.N0 S)) (S.L ^ j))))).subset ?_
  rintro ⟨i, x, x', γ⟩ ⟨-, -, -, hd, hγ, -⟩
  simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_setOf_eq]
  rw [hγ.2.2]; exact hd

/-- A bond with both ends in `X` has the same value at quadruples which agree on `X`. -/
lemma val_eq_of_eqOn {Φ Φ' : Quad S N} {X : Set Fine} (h : Φ.EqOn Φ' X) {b : Bond (SequenceAverages.N0 S)}
    (hb : b.site ∈ X ∧ b.plus ∈ X) : Φ.U.val b = Φ'.U.val b := by
  obtain ⟨x, μ, s⟩ := b
  cases s
  · have hp : (⟨x, μ, false⟩ : Bond (SequenceAverages.N0 S)).plus = x - unit _ μ := rfl
    rw [hp] at hb
    have hx : x - unit _ μ + unit _ μ = x := by abel
    have e := (h.2.1 μ (x - unit _ μ) hb.2 (by rw [hx]; exact hb.1)).1
    simp only [Config.val, Bool.false_eq_true, ↓reduceIte]
    rw [e]
  · simp only [Config.val, ↓reduceIte]
    exact (h.2.1 μ x hb.1 hb.2).1

lemma hol_eq_of_eqOn {Φ Φ' : Quad S N} {X : Set Fine} (h : Φ.EqOn Φ' X) :
    ∀ γ : List (Bond (SequenceAverages.N0 S)), pathIn X γ → Φ.U.hol γ = Φ'.U.hol γ
  | [], _ => rfl
  | b :: γ, hγ => by
    rw [hol_cons, hol_cons, val_eq_of_eqOn h (hγ b (List.mem_cons_self ..)),
      hol_eq_of_eqOn h γ fun b' hb' => hγ b' (List.mem_cons_of_mem _ hb')]

/-- **The size of the second entry depends on the quadruple on `□̃⁹` only.** -/
lemma vxSize_congr (q : Cube S hM hR) (β : ℝ) {Φ Φ' : Quad S N} (h : Φ.EqOn Φ' (enl q 9)) :
    vxSize q β Φ = vxSize q β Φ' := by
  have hK : ∀ i x, plaqIn (enl q 9) i x → Φ.K i.1 i.2 x = Φ'.K i.1 i.2 x := fun i x hx =>
    h.2.2 i.1 i.2 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  have hψ : ∀ (u : Unit) x, siteIn (enl q 9) u x → Φ.ψ x = Φ'.ψ x := fun _ x hx => h.1 x hx
  have hp : ∀ μ x, bondIn (enl q 9) μ x → Φ.p μ x = Φ'.p μ x := fun μ x hx => (h.2.1 μ x hx.1 hx.2).2
  have sK : supIn (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl q 9)) =
      supIn (fun i : Fin 4 × Fin 4 => Φ'.K i.1 i.2) (plaqIn (enl q 9)) := by
    unfold supIn
    exact congrArg sSup (Set.image_congr fun a ha => by dsimp only; rw [hK a.1 a.2 ha])
  have sψ : supIn (fun _ : Unit => Φ.ψ) (siteIn (enl q 9)) = supIn (fun _ : Unit => Φ'.ψ) (siteIn (enl q 9)) := by
    unfold supIn
    exact congrArg sSup (Set.image_congr fun a ha => by dsimp only; rw [hψ a.1 a.2 ha])
  have sp' : supIn Φ.p (bondIn (enl q 9)) = supIn Φ'.p (bondIn (enl q 9)) := by
    unfold supIn
    exact congrArg sSup (Set.image_congr fun a ha => by rw [hp a.1 a.2 ha])
  have hKh : holdIn q.1 Φ.U β (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl q 9)) (enl q 9) =
      holdIn q.1 Φ'.U β (fun i : Fin 4 × Fin 4 => Φ'.K i.1 i.2) (plaqIn (enl q 9)) (enl q 9) := by
    unfold holdIn
    refine congrArg sSup (Set.image_congr fun a ha => ?_)
    unfold holdTerm
    dsimp only
    rw [hol_eq_of_eqOn h a.2.2.2 ha.2.2.2.2.2, hK a.1 a.2.1 ha.1, hK a.1 a.2.2.1 ha.2.1]
  have hψh : holdIn q.1 Φ.U β (fun _ : Unit => Φ.ψ) (siteIn (enl q 9)) (enl q 9) =
      holdIn q.1 Φ'.U β (fun _ : Unit => Φ'.ψ) (siteIn (enl q 9)) (enl q 9) := by
    unfold holdIn
    refine congrArg sSup (Set.image_congr fun a ha => ?_)
    unfold holdTerm
    dsimp only
    rw [hol_eq_of_eqOn h a.2.2.2 ha.2.2.2.2.2, hψ a.1 a.2.1 ha.1, hψ a.1 a.2.2.1 ha.2.1]
  unfold vxSize
  rw [sK, sψ, sp', hKh, hψh]

section Open

local notation "Vt" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
  Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

lemma vx_link_analyticAt (U : Config N (SequenceAverages.N0 S)) (v₀ : Vt) (μ : Fin 4) (z : Fine) :
    AnalyticAt ℂ (fun v : Vt => (((Quad.move U v).U μ z : GLN) : Mat)) v₀ := by
  have h1 : AnalyticAt ℂ (fun v : Vt => v.1) v₀ := analyticAt_fst
  have hlin : AnalyticAt ℂ (fun v : Vt => ((SequenceAverages.a0 S : ℝ) : ℂ) • v.1) v₀ :=
    h1.fun_const_smul (c := ((SequenceAverages.a0 S : ℝ) : ℂ))
  exact (RelativeAverage.moveC_analyticAt U (((SequenceAverages.a0 S : ℝ) : ℂ) • v₀.1) μ z).comp_of_eq hlin rfl

lemma move_hol_cont (U : Config N (SequenceAverages.N0 S)) (v₀ : Vt) (γ : List (Bond (SequenceAverages.N0 S))) :
    ContinuousAt (fun v : Vt => (((Quad.move U v).U.hol γ : GLN) : Mat)) v₀ :=
  (RelativeAverage.hol_analyticAt (fun v : Vt => (Quad.move U v).U) (vx_link_analyticAt U v₀) γ).continuousAt

lemma move_holinv_cont (U : Config N (SequenceAverages.N0 S)) (v₀ : Vt)
    (γ : List (Bond (SequenceAverages.N0 S))) :
    ContinuousAt (fun v : Vt => ((((Quad.move U v).U.hol γ)⁻¹ : GLN) : Mat)) v₀ :=
  (RelativeAverage.inv_analyticAt
    (RelativeAverage.hol_analyticAt (fun v : Vt => (Quad.move U v).U) (vx_link_analyticAt U v₀) γ)).continuousAt

lemma holdTerm_cont {ι : Type*} (j : ℕ) (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (v₀ : Vt)
    (F : Vt → ι → Fine → Mat) (hF : ∀ i x, ContinuousAt (fun v => F v i x) v₀)
    (a : ι × Fine × Fine × List (Bond (SequenceAverages.N0 S))) :
    ContinuousAt (fun v => holdTerm j (Quad.move U v).U β (F v) a) v₀ := by
  show ContinuousAt (fun v => ((Blocks.d1 a.2.1 a.2.2.1 : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
    ‖Ad ((Quad.move U v).U.hol a.2.2.2) (F v a.1 a.2.2.1) - F v a.1 a.2.1‖) v₀
  have h : ContinuousAt (fun v => Ad ((Quad.move U v).U.hol a.2.2.2) (F v a.1 a.2.2.1) - F v a.1 a.2.1) v₀ := by
    simp only [Ad]
    exact (((move_hol_cont U v₀ _).mul (hF _ _)).mul (move_holinv_cont U v₀ _)).sub (hF _ _)
  exact continuousAt_const.mul h.norm

/-- **The size of the second entry is below `γ` near a quadruple where it is below `γ`**, for a fixed gauge field. -/
lemma vxSize_ev_lt (q : Cube S hM hR) (β γ : ℝ) (U : Config N (SequenceAverages.N0 S)) (v₀ : Vt)
    (h : vxSize q β (Quad.move U v₀) < γ) : ∀ᶠ v in 𝓝 v₀, vxSize q β (Quad.move U v) < γ := by
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have hc2 : 0 ≤ sp S.L S.k q.1 ^ 2 := by positivity
  have hc3 : 0 ≤ sp S.L S.k q.1 ^ 3 := by positivity
  set ε := (γ - vxSize q β (Quad.move U v₀)) / (4 * sp S.L S.k q.1 ^ 2 + sp S.L S.k q.1 ^ 3 + 1) with hεd
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have cK : ∀ (i : Fin 4 × Fin 4) (x : Fine), ContinuousAt (fun v : Vt => (Quad.move U v).K i.1 i.2 x) v₀ :=
    fun i x => by
      show ContinuousAt (fun v : Vt => v.2.1 i.1 i.2 x) v₀
      fun_prop
  have cψ : ∀ (i : Unit) (x : Fine), ContinuousAt (fun v : Vt => (Quad.move U v).ψ x) v₀ := fun _ x => by
    show ContinuousAt (fun v : Vt => v.2.2.1 x) v₀
    fun_prop
  have cp : ∀ (μ : Fin 4) (x : Fine), ContinuousAt (fun v : Vt => (Quad.move U v).p μ x) v₀ := fun μ x => by
    show ContinuousAt (fun v : Vt => v.2.2.2 μ x) v₀
    fun_prop
  have e1 : ∀ᶠ v in 𝓝 v₀, supIn (fun i : Fin 4 × Fin 4 => (Quad.move U v).K i.1 i.2) (plaqIn (enl q 9)) ≤
      supIn (fun i : Fin 4 × Fin 4 => (Quad.move U v₀).K i.1 i.2) (plaqIn (enl q 9)) + ε :=
    sSup_image_ev_le (supIn_idx_finite (plaqIn (enl q 9)))
      (fun (v : Vt) (a : (Fin 4 × Fin 4) × Fine) => ‖(Quad.move U v).K a.1.1 a.1.2 a.2‖)
      (fun a _ => (cK a.1 a.2).norm) hε
  have e2 : ∀ᶠ v in 𝓝 v₀,
      holdIn q.1 (Quad.move U v).U β (fun i : Fin 4 × Fin 4 => (Quad.move U v).K i.1 i.2) (plaqIn (enl q 9))
        (enl q 9) ≤
      holdIn q.1 (Quad.move U v₀).U β (fun i : Fin 4 × Fin 4 => (Quad.move U v₀).K i.1 i.2) (plaqIn (enl q 9))
        (enl q 9) + ε :=
    sSup_image_ev_le (holdIdx_finite q.1 (plaqIn (enl q 9)) (enl q 9))
      (fun (v : Vt) a => holdTerm q.1 (Quad.move U v).U β (fun i : Fin 4 × Fin 4 => (Quad.move U v).K i.1 i.2) a)
      (fun a _ => holdTerm_cont q.1 U β v₀ (fun v (i : Fin 4 × Fin 4) => (Quad.move U v).K i.1 i.2) cK a) hε
  have e3 : ∀ᶠ v in 𝓝 v₀, supIn (fun _ : Unit => (Quad.move U v).ψ) (siteIn (enl q 9)) ≤
      supIn (fun _ : Unit => (Quad.move U v₀).ψ) (siteIn (enl q 9)) + ε :=
    sSup_image_ev_le (supIn_idx_finite (siteIn (enl q 9)))
      (fun (v : Vt) (a : Unit × Fine) => ‖(Quad.move U v).ψ a.2‖) (fun a _ => (cψ a.1 a.2).norm) hε
  have e4 : ∀ᶠ v in 𝓝 v₀,
      holdIn q.1 (Quad.move U v).U β (fun _ : Unit => (Quad.move U v).ψ) (siteIn (enl q 9)) (enl q 9) ≤
      holdIn q.1 (Quad.move U v₀).U β (fun _ : Unit => (Quad.move U v₀).ψ) (siteIn (enl q 9)) (enl q 9) + ε :=
    sSup_image_ev_le (holdIdx_finite q.1 (siteIn (enl q 9)) (enl q 9))
      (fun (v : Vt) a => holdTerm q.1 (Quad.move U v).U β (fun _ : Unit => (Quad.move U v).ψ) a)
      (fun a _ => holdTerm_cont q.1 U β v₀ (fun v (_ : Unit) => (Quad.move U v).ψ) cψ a) hε
  have e5 : ∀ᶠ v in 𝓝 v₀, supIn (Quad.move U v).p (bondIn (enl q 9)) ≤
      supIn (Quad.move U v₀).p (bondIn (enl q 9)) + ε :=
    sSup_image_ev_le (supIn_idx_finite (bondIn (enl q 9)))
      (fun (v : Vt) (a : Fin 4 × Fine) => ‖(Quad.move U v).p a.1 a.2‖) (fun a _ => (cp a.1 a.2).norm) hε
  filter_upwards [e1, e2, e3, e4, e5] with v h1 h2 h3 h4 h5
  have hle : vxSize q β (Quad.move U v) ≤
      vxSize q β (Quad.move U v₀) + (4 * sp S.L S.k q.1 ^ 2 + sp S.L S.k q.1 ^ 3) * ε := by
    have k1 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc2
    have k2 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hc2
    have k3 := mul_le_mul_of_nonneg_left h5 hc3
    unfold vxSize
    nlinarith [k1, k2, k3]
  have hγ : vxSize q β (Quad.move U v₀) + (4 * sp S.L S.k q.1 ^ 2 + sp S.L S.k q.1 ^ 3 + 1) * ε = γ := by
    rw [hεd, mul_div_cancel₀ _ (by positivity : (4 * sp S.L S.k q.1 ^ 2 + sp S.L S.k q.1 ^ 3 + 1) ≠ 0)]
    ring
  nlinarith [hle, hγ, hε]

/-- **`𝔔^γ_v` is a family of local domains** (`lem:vertex-walks`, "the local domains"). -/
theorem qvT_localDomains {G : GaugeGroup N} (hG : G.LieInput) {ccube : ℝ} (hc : ccube ≤ 1 / 256) (γ β : ℝ) :
    IsLocalDomains G (QvT (hM := hM) (hR := hR) G ccube γ β) := by
  have hQu := qu_localDomains (hM := hM) (hR := hR) hG hc
  refine ⟨fun q r Φ Φ' hEq => ?_, fun q r U v hv hmem => ?_⟩
  · unfold QvT
    split_ifs with hr
    · subst hr
      have h1 := hQu.1 q 0 Φ Φ' hEq
      simp only [Qu, if_true] at h1
      simp only [Set.mem_setOf_eq]
      rw [h1, vxSize_congr q β hEq]
    · exact Iff.rfl
  · unfold QvT at hmem ⊢
    split_ifs with hr
    · rw [if_pos hr] at hmem
      subst hr
      obtain ⟨hS, hlt⟩ := hmem
      have hQ := hQu.2 q 0 U v hv (by simp only [Qu, if_true]; exact hS)
      filter_upwards [hQ, vxSize_ev_lt q β γ U v hlt] with v' h1 h2 hv'
      have h1' := h1 hv'
      simp only [Qu, if_true] at h1'
      exact ⟨h1', h2⟩
    · exact Eventually.of_forall fun _ _ => Set.mem_univ _

/-- `𝔔^γ_v(□, r) ⊂ 𝔔_u(□, r)`. -/
lemma QvT_sub_Qu {G : GaugeGroup N} (ccube γ β : ℝ) (q : Cube S hM hR) (r : ℕ) :
    QvT (hM := hM) (hR := hR) G ccube γ β q r ⊆ Qu (hM := hM) (hR := hR) G ccube q r := by
  unfold QvT Qu
  split_ifs
  · exact fun Φ h => h.1
  · exact subset_rfl

end Open

end WalkFamilies
end CoreLean

end
