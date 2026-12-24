module

public import CoreLean.RetainedTripleSetRemainder
public import CoreLean.RetainedConstraintRemainderJoint
public import CoreLean.RetainedCubePairOperatorLocality
public import CoreLean.PairDirichletQuadraticAnalytic

@[expose] public section

/-! Joint holomorphy of the physical remainder for a pair given on a set. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds SFLocality BlockFormDirichlet BlockFormDirichlet.LayerBump
  RetainedVariational MultiscaleAverages

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

/-- Agreement of the given fields on the bonds of (Y) supplies the fine
links of every averaging cone read by the supported triple. -/
theorem retainedTripleSet_average_cone_on_cubes {Z : Set Torus}
    (hn : ∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l)
    (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (b : retainedTripleSetRows Z) {P : Fin 4 → Fine → Prop}
    (hP : ∀ y ∈ retainedTripleSetEnlargement Z, ∀ i x,
      x ∈ bondsOf (S.ef ⁻¹' retainedTripleSetCube y) i → P i x) :
    ConeB (hS S) S.mT S.k P b.val.scale b.val.val.2.2 (crd S b.val.scale b.val.val.2.1) := by
  let y := b.val.val.2.1
  have hy : y ∈ retainedTripleSetEnlargement Z :=
    retainedTripleSet_mem_enlargement b.property (by rw [dist_self]; exact (a0_pos S).le)
  have hRegion (x : Fine) (hx : x ∈ rowBox S b.val) : S.ef x ∈ retainedTripleSetCube y :=
    (retainedTripleSet_row_box hRM b hx).2
  have hCone := coneB_Xc S hn (rowIndex_mem S b.val)
    (fun i x hx hx' => hP y hy i x
      ⟨hRegion x (Xc_subset_rowBox S b.val hx),hRegion _ (Xc_subset_rowBox S b.val hx')⟩)
  rwa [ef_initialFine] at hCone

/-- Agreement of the given fields on the bonds of (Y) supplies the fine
links of every averaging cone read by the supported triple. -/
theorem retainedTripleSet_average_cone {Z Y : Set Torus}
    (hn : ∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l)
    (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (hY : ∀ x ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube x ⊆ Y)
    (b : retainedTripleSetRows Z) {P : Fin 4 → Fine → Prop}
    (hP : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i → P i x) :
    ConeB (hS S) S.mT S.k P b.val.scale b.val.val.2.2 (crd S b.val.scale b.val.val.2.1) :=
  retainedTripleSet_average_cone_on_cubes hn hRM b
    (fun y hy i x hx => hP i x ⟨hY y hy hx.1,hY y hy hx.2⟩)
/-- The actual nonlinear row average and quadratic coefficient are
analytic in the local moved field and their fine arguments. -/
theorem retainedTripleSet_row_joint (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mM →
      4*S.L ≤ S.R*S.L^S.mM →
      ∀ (Z Y : Set (Tor (ellT S.L S.mT))) (εp α₁ : ℝ) (trivial : Prop),
      (∀ x ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube x ⊆ Y) →
      0 ≤ εp → (S.L : ℝ)^2*εp ≤ c → 0 ≤ α₁ → (S.L : ℝ)*α₁ ≤ c →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → Config N (SequenceAverages.N0 S)) (q₀ : E),
        (∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i →
          AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀) →
        RetainedTripleSetBackground (G := G) Z (V q₀) εp α₁ trivial →
        ∀ b : retainedTripleSetRows Z,
          (∀ A B : Form1 N (SequenceAverages.N0 S),
            AnalyticAt ℂ (fun q => retainedTripleSetQuadratic Z (V q) A B b) q₀) ∧
          ∀ (A : Form1 N (SequenceAverages.N0 S)) (t : ℝ),
            0 ≤ t → t ≤ r →
            (∀ e ∈ layerAverageSupport S b.val, b.val.ac * ‖A e.2 e.1‖ ≤ t) →
            AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) =>
              retainedTripleSetRemainder Z (V p.1) p.2 b) (q₀,A) := by
  obtain ⟨r,hr,hJoint⟩ := constraintRemainderRow_joint (N := N) ((L-1)/2) (by omega)
  obtain ⟨c,hc,hLevel⟩ := retainedTripleSet_average_levels_lie G hGc hconn L hL hr
  refine ⟨c,r,hc,hr,?_⟩
  intro S hSL hm hRM Z Y εp α₁ trivial hY hε hεc hα hαc E _ _ V q₀ hV hBg b
  let W (q : E) : Config N (SequenceAverages.N0 S) := fun i x =>
    if x ∈ bondsOf (S.ef ⁻¹' Y) i then V q i x else V q₀ i x
  have hW₀ : W q₀ = V q₀ := by funext i x; simp only [W,ite_self]
  have hW (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : AnalyticAt ℂ (fun q => (W q i x : Mat)) q₀ := by
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Y) i
    · simpa only [W,ite_eq_left hx] using hV i x hx
    · simpa only [W,ite_eq_right hx] using (analyticAt_const (v := (V q₀ i x : Mat)) (x := q₀))
  have hn := CoreLean.SFBounds.hn_of_mM S hm
  have hRM' : 2*S.L ≤ S.R*S.L^S.mM :=
    (Nat.mul_le_mul_right S.L (show 2 ≤ 4 by decide)).trans hRM
  have hCone (q : E) : ConeB (hS S) S.mT S.k (fun i x => W q i x = V q i x)
      b.val.scale b.val.val.2.2 (crd S b.val.scale b.val.val.2.1) :=
    retainedTripleSet_average_cone hn hRM' hY b (fun _ _ hx => ite_eq_left hx)
  have hAvg (q : E) (B : Form1 N (SequenceAverages.N0 S)) :
      Qseq S (fun _ => True) logUnit (W q) B b.val = Qseq S (fun _ => True) logUnit (V q) B b.val := by
    rw [Qseq_apply,Qseq_apply]
    exact Qcomp_local hn (W q) (V q) B _ _ _ (hCone q)
  have hRem (q : E) (B : Form1 N (SequenceAverages.N0 S)) :
      remMap S (fun _ => True) logUnit (W q) b.val B =
        remMap S (fun _ => True) logUnit (V q) b.val B :=
    retained_pair_Bseq_local (W q) (V q) (aC S • B) hn _ _ _ (hCone q)
  have hChart : RegionalAverageLevelsLie G S (W q₀) b.val.scale (initialFine S b.val)
      (initialFine_inLat S b.val) b.val.val.2.2 r := by
    rw [hW₀]
    exact hLevel S hSL hm hRM Z (V q₀) εp α₁ trivial hε hεc hα hαc hBg b
  have hQgood := retainedTripleSet_good_average_row G S hn (W q₀) b.val r hChart
  obtain ⟨⟨d,_,_⟩⟩ := hChart.2.2
  have hQ (B : Form1 N (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun q => Qseq S (fun _ => True) logUnit (W q) B b.val) q₀ := by
    simp only [Qseq_apply]
    exact SFAnalytic.Qcomp_analyticAt W hW hn B b.val.scale b.val.property.1 _ _ hQgood
  have hEq : hS S = (L-1)/2 := by simp only [hS,hSL]
  constructor
  · intro A B
    have h := C2_background_analyticAt W hW hn b.val hQgood A B
    apply h.congr
    apply Filter.Eventually.of_forall
    intro q
    have hh := funext (hRem q)
    change (((2 * b.val.ac : ℝ) : ℂ))⁻¹ •
        fderiv ℂ (fderiv ℂ (remMap S (fun _ => True) logUnit (W q) b.val)) 0 A B =
      (((2 * b.val.ac : ℝ) : ℂ))⁻¹ •
        fderiv ℂ (fderiv ℂ (remMap S (fun _ => True) logUnit (V q) b.val)) 0 A B
    rw [hh]
  · intro A t ht htr hAt
    have hR := hJoint S hEq W q₀ hW b.val hn hQgood r hr.le le_rfl d A t ht htr hAt
    have hC := (hR.sub (constraintLinearRow_joint W b.val q₀ A hQ)).fun_const_smul (c := (b.val.ac : ℂ)⁻¹)
    apply hC.congr
    apply Filter.Eventually.of_forall
    intro p
    change (b.val.ac : ℂ)⁻¹ • (remMap S (fun _ => True) logUnit (W p.1) b.val p.2 -
        RemainderLink.Lseq S (fun _ => True) logUnit (W p.1) b.val p.2) =
      (b.val.ac : ℂ)⁻¹ • (remMap S (fun _ => True) logUnit (V p.1) b.val p.2 -
        RemainderLink.Lseq S (fun _ => True) logUnit (V p.1) b.val p.2)
    rw [hRem p.1 p.2,RemainderLink.Lseq_apply,RemainderLink.Lseq_apply,hAvg p.1 p.2]

/-- The nonlinear and quadratic row averages read only the given pair
on the averaging cone. -/
theorem retainedTripleSet_averages_congr_on_cubes {Z : Set Torus}
    (hn : ∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l)
    (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (V V' : Cfg) (hV : ∀ y ∈ retainedTripleSetEnlargement Z, ∀ i x,
      x ∈ bondsOf (S.ef ⁻¹' retainedTripleSetCube y) i → V i x = V' i x)
    (A : Forms) :
    retainedTripleSetRemainder Z V A = retainedTripleSetRemainder Z V' A ∧
      ∀ B : Forms, retainedTripleSetQuadratic Z V A B = retainedTripleSetQuadratic Z V' A B := by
  have hCone (b : retainedTripleSetRows Z) :=
    retainedTripleSet_average_cone_on_cubes hn hRM b hV
  have hRem (b : retainedTripleSetRows Z) :
      remMap S (fun _ => True) logUnit V b.val = remMap S (fun _ => True) logUnit V' b.val :=
    funext fun W => retained_pair_Bseq_local V V' (aC S • W) hn _ _ _ (hCone b)
  constructor
  · funext b
    have hQ : Qseq S (fun _ => True) logUnit V A b.val =
        Qseq S (fun _ => True) logUnit V' A b.val := by
      rw [Qseq_apply,Qseq_apply]
      exact Qcomp_local hn V V' A _ _ _ (hCone b)
    change (b.val.ac : ℂ)⁻¹ • (remMap S (fun _ => True) logUnit V b.val A -
      RemainderLink.Lseq S (fun _ => True) logUnit V b.val A) =
      (b.val.ac : ℂ)⁻¹ • (remMap S (fun _ => True) logUnit V' b.val A -
      RemainderLink.Lseq S (fun _ => True) logUnit V' b.val A)
    rw [hRem,RemainderLink.Lseq_apply,RemainderLink.Lseq_apply,hQ]
  · intro B
    funext b
    change (((2*b.val.ac : ℝ) : ℂ))⁻¹ • (fderiv ℂ (fderiv ℂ (remMap S (fun _ => True) logUnit V b.val)) 0 A B) =
      (((2*b.val.ac : ℝ) : ℂ))⁻¹ • (fderiv ℂ (fderiv ℂ (remMap S (fun _ => True) logUnit V' b.val)) 0 A B)
    rw [hRem]

/-- The nonlinear and quadratic row averages read only the given pair
on the averaging cone. -/
theorem retainedTripleSet_averages_congr {Z Y : Set Torus}
    (hn : ∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l)
    (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (hY : ∀ x ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube x ⊆ Y)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i → V i x = V' i x)
    (A : Forms) :
    retainedTripleSetRemainder Z V A = retainedTripleSetRemainder Z V' A ∧
      ∀ B : Forms, retainedTripleSetQuadratic Z V A B = retainedTripleSetQuadratic Z V' A B :=
  retainedTripleSet_averages_congr_on_cubes hn hRM V V'
    (fun y hy i x hx => hV i x ⟨hY y hy hx.1,hY y hy hx.2⟩) A
end CoreLean.WalkLocal

end
