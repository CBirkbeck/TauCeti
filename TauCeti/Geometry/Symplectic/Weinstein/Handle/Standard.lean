/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Prod.Metric
public import TauCeti.Geometry.Symplectic.Standard.L2
public import TauCeti.Geometry.Symplectic.Weinstein.Handle.Linear
import TauCeti.Analysis.ODE.ExponentialDichotomy.StableSubspace
import TauCeti.Geometry.Manifold.Flow.NormedSpace

/-!
# The standard Weinstein handle

Let `V` and `U` be finite-dimensional real inner product spaces and `τ` a linear symplectic form on
`U`. For `a > 0`, the **standard Weinstein handle** of index `k = dim V` is the space `(V × V) × U`,
with the symplectic form `dx ∧ dy ⊕ τ` and the linear Liouville field

`Z (x, y, u) = (-a x, (1 + a) y, u / 2)`

(`TauCeti.weinsteinHandleField`). For `a = 1 / 2` it is the model of Ganatra, Pardon and Shende,
`½ (-x ∂ₓ + 3 y ∂_y) + ½ u ∂ᵤ`, and for `a = 1` that of Weinstein. The dimension is `2 n` for
`2 n = 2 k + dim U`, so `k ≤ n`, with equality when `U = 0`.

The flow is `(e ^ (-a t) x, e ^ ((1 + a) t) y, e ^ (t / 2) u)`. So the core, the stable set of the
origin, is the `k`-dimensional subspace `{y = 0, u = 0}`, which is isotropic, and the cocore, the
unstable set, is the `(2 n - k)`-dimensional subspace `{x = 0}`, which is coisotropic. They are
transverse, and both are Lagrangian when `U = 0`. The field is gradient-like near the origin for a
function with a nondegenerate critical point of index `k`, so the model is a Weinstein `k`-handle in
the sense of `TauCeti.IsWeinsteinHandleAt`.

## Main definitions

* `TauCeti.WeinsteinHandleModel`: the Euclidean product `(V × V) × U`.
* `TauCeti.weinsteinHandleField`: the field `(x, y, u) ↦ (-a x, (1 + a) y, u / 2)`.

## Main results

* `TauCeti.isLinearLiouvilleField_weinsteinHandleField`: it is a Liouville field of `dx ∧ dy ⊕ τ`.
* `TauCeti.flowOf_weinsteinHandleField`: its flow.
* `TauCeti.tendsto_flowOf_weinsteinHandleField_atTop_iff`,
  `TauCeti.tendsto_flowOf_weinsteinHandleField_atBot_iff`: the core is `{y = 0, u = 0}` and the
  cocore is `{x = 0}`.
* `TauCeti.isCompl_stableSubspace_unstableSubspace_weinsteinHandleField`: the core and the cocore
  are transverse.
* `TauCeti.isIsotropic_stableSubspace_weinsteinHandleField`,
  `TauCeti.isCoisotropic_unstableSubspace_weinsteinHandleField`: the core is isotropic and the
  cocore is coisotropic. Both are Lagrangian if `U = 0`
  (`TauCeti.isLagrangian_stableSubspace_weinsteinHandleField`,
  `TauCeti.isLagrangian_unstableSubspace_weinsteinHandleField`).
* `TauCeti.isWeinsteinHandleAt_weinsteinHandleField`: the model is a Weinstein handle of index
  `dim V`.

## References

* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), arXiv:1809.03427, §5.2, (5.4).
* A. Weinstein, *Contact surgery and symplectic handlebodies*, Hokkaido Math. J. 20 (1991).
-/

public section

open Filter Module Topology
open scoped InnerProductSpace Manifold

namespace TauCeti

/-- Two points of the Euclidean product `(V × V) × U` with the same coordinates are equal. -/
private theorem ext_model {V U : Type*} {v w : WithLp 2 (WithLp 2 (V × V) × U)}
    (hx : v.fst.fst = w.fst.fst) (hy : v.fst.snd = w.fst.snd) (hu : v.snd = w.snd) : v = w :=
  WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext hx hy)) hu)

/-- A point of the Euclidean product `(V × V) × U` is the sum of its three coordinate parts. -/
private theorem eq_add_add {V U : Type*} [NormedAddCommGroup V] [NormedAddCommGroup U]
    (v : WithLp 2 (WithLp 2 (V × V) × U)) :
    v = WithLp.toLp 2 (WithLp.toLp 2 (v.fst.fst, 0), 0) +
      (WithLp.toLp 2 (WithLp.toLp 2 (0, v.fst.snd), 0) + WithLp.toLp 2 (0, v.snd)) :=
  ext_model (by simp) (by simp) (by simp)

variable (V U : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]

/-- The space `(V × V) × U` of the standard Weinstein handle of index `dim V`, with the norm
`‖x‖² + ‖y‖² + ‖u‖²` of the Euclidean product. -/
abbrev WeinsteinHandleModel : Type _ := WithLp 2 (WithLp 2 (V × V) × U)

/-- The linear field `(x, y, u) ↦ (-a x, (1 + a) y, u / 2)` of the standard Weinstein handle. -/
noncomputable def weinsteinHandleField (a : ℝ) :
    WeinsteinHandleModel V U →L[ℝ] WeinsteinHandleModel V U :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (V × V)) U).symm.toContinuousLinearMap ∘L
    (((WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toContinuousLinearMap ∘L
      ((-a) • WithLp.fstL 2 ℝ V V).prod ((1 + a) • WithLp.sndL 2 ℝ V V) ∘L
        WithLp.fstL 2 ℝ (WithLp 2 (V × V)) U).prod
      ((2⁻¹ : ℝ) • WithLp.sndL 2 ℝ (WithLp 2 (V × V)) U))

variable {V U} {a : ℝ}

/-- The coordinate formula for the field of the standard Weinstein handle. -/
@[simp]
theorem weinsteinHandleField_apply (a : ℝ) (v : WeinsteinHandleModel V U) :
    weinsteinHandleField V U a v =
      WithLp.toLp 2 (WithLp.toLp 2 (-a • v.fst.fst, (1 + a) • v.fst.snd), (2⁻¹ : ℝ) • v.snd) :=
  (rfl)

/-- **The field of the standard Weinstein handle is a Liouville field** of the form
`dx ∧ dy ⊕ τ`, for every linear symplectic form `τ` on `U`, since `-a + (1 + a) = 1` and
`1 / 2 + 1 / 2 = 1`. -/
theorem isLinearLiouvilleField_weinsteinHandleField (τ : SymplecticForm U) (a : ℝ) :
    (stdSymplecticFormL2.prodL2 τ).IsLinearLiouvilleField (weinsteinHandleField V U a) :=
  SymplecticForm.isLinearLiouvilleField_iff.2 fun v w ↦ by
    simp only [weinsteinHandleField_apply, SymplecticForm.prodL2_apply, stdSymplecticFormL2_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, real_inner_smul_left, real_inner_smul_right, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    ring

/-- The field of the standard Weinstein handle is a symmetric operator. -/
theorem isSymmetric_weinsteinHandleField (a : ℝ) :
    (weinsteinHandleField V U a : WeinsteinHandleModel V U →ₗ[ℝ] _).IsSymmetric := fun v w ↦ by
  simp [WithLp.prod_inner_apply, real_inner_smul_left, real_inner_smul_right]

/-- The `x` directions are eigenvectors with eigenvalue `-a`. -/
private theorem field_apply_x (a : ℝ) (x : V) :
    weinsteinHandleField V U a (WithLp.toLp 2 (WithLp.toLp 2 (x, 0), 0)) =
      (-a) • WithLp.toLp 2 (WithLp.toLp 2 (x, 0), 0) :=
  ext_model (by simp) (by simp) (by simp)

/-- The `y` directions are eigenvectors with eigenvalue `1 + a`. -/
private theorem field_apply_y (a : ℝ) (y : V) :
    weinsteinHandleField V U a (WithLp.toLp 2 (WithLp.toLp 2 (0, y), 0)) =
      (1 + a) • WithLp.toLp 2 (WithLp.toLp 2 (0, y), 0) :=
  ext_model (by simp) (by simp) (by simp)

/-- The `u` directions are eigenvectors with eigenvalue `1 / 2`. -/
private theorem field_apply_u (a : ℝ) (u : U) :
    weinsteinHandleField V U a (WithLp.toLp 2 (0, u)) = (2⁻¹ : ℝ) • WithLp.toLp 2 (0, u) :=
  ext_model (by simp) (by simp) (by simp)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]

/-- **The flow of the standard Weinstein handle** is
`(x, y, u) ↦ (e ^ (-a t) x, e ^ ((1 + a) t) y, e ^ (t / 2) u)`. -/
theorem flowOf_weinsteinHandleField (a t : ℝ) (v : WeinsteinHandleModel V U) :
    flowOf (I := 𝓘(ℝ, WeinsteinHandleModel V U)) (fun w ↦ weinsteinHandleField V U a w) t v =
      WithLp.toLp 2 (WithLp.toLp 2 (Real.exp (-a * t) • v.fst.fst,
        Real.exp ((1 + a) * t) • v.fst.snd), Real.exp (2⁻¹ * t) • v.snd) := by
  rw [ContinuousLinearMap.flowOf_apply]
  conv_lhs => rw [eq_add_add v]
  rw [map_add, map_add, ContinuousLinearMap.exp_smul_apply_of_apply_eq_smul (field_apply_x a _),
    ContinuousLinearMap.exp_smul_apply_of_apply_eq_smul (field_apply_y a _),
    ContinuousLinearMap.exp_smul_apply_of_apply_eq_smul (field_apply_u a _)]
  exact ext_model (by simp) (by simp) (by simp)

/-- For `a ≠ 0` and `a ≠ -1`, in particular for `a > 0`, the field of the standard Weinstein handle
has a Lyapunov form, so it is hyperbolic. -/
theorem hasLyapunovForm_weinsteinHandleField (ha : a ≠ 0) (ha' : a ≠ -1) :
    (weinsteinHandleField V U a).HasLyapunovForm := by
  refine ContinuousLinearMap.hasLyapunovForm_of_isSymmetric_of_injective
    (isSymmetric_weinsteinHandleField a) ((injective_iff_map_eq_zero _).2 fun v hv ↦ ?_)
  have h1 : 1 + a ≠ 0 := fun h ↦ ha' (by linarith)
  have hx := congr(($hv).fst.fst)
  have hy := congr(($hv).fst.snd)
  have hu := congr(($hv).snd)
  simp only [weinsteinHandleField_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.zero_fst,
    WithLp.zero_snd, smul_eq_zero, neg_eq_zero, ha, h1, inv_eq_zero, two_ne_zero,
    false_or] at hx hy hu
  exact ext_model hx hy hu

/-- **The core and the cocore of the standard Weinstein handle are transverse**: the model is the
direct sum of the stable and the unstable subspace. -/
theorem isCompl_stableSubspace_unstableSubspace_weinsteinHandleField (ha : a ≠ 0) (ha' : a ≠ -1) :
    IsCompl (weinsteinHandleField V U a).stableSubspace
      (weinsteinHandleField V U a).unstableSubspace :=
  (hasLyapunovForm_weinsteinHandleField ha ha').isCompl_stableSubspace_unstableSubspace

/-- The point with coordinates `(x, 0, 0)` is stable for `a > 0`. -/
private theorem x_mem_stableSubspace (ha : 0 < a) (x : V) :
    WithLp.toLp 2 (WithLp.toLp 2 (x, 0), 0) ∈ (weinsteinHandleField V U a).stableSubspace := by
  rcases eq_or_ne (WithLp.toLp 2 (WithLp.toLp 2 (x, 0), 0) : WeinsteinHandleModel V U) 0 with h | h
  · exact h ▸ zero_mem _
  · exact (ContinuousLinearMap.mem_stableSubspace_iff_of_apply_eq_smul (field_apply_x a x) h).2
      (neg_lt_zero.2 ha)

/-- The point with coordinates `(0, y, u)` is unstable for `a > -1`. -/
private theorem yu_mem_unstableSubspace (ha : -1 < a) (y : V) (u : U) :
    WithLp.toLp 2 (WithLp.toLp 2 (0, y), 0) + WithLp.toLp 2 (0, u) ∈
      (weinsteinHandleField V U a).unstableSubspace := by
  have key {μ : ℝ} (hμ : 0 < μ) {v : WeinsteinHandleModel V U}
      (hv : weinsteinHandleField V U a v = μ • v) :
      v ∈ (weinsteinHandleField V U a).unstableSubspace := by
    rcases eq_or_ne v 0 with rfl | h
    · exact zero_mem _
    · exact (ContinuousLinearMap.mem_unstableSubspace_iff_of_apply_eq_smul hv h).2 hμ
  exact add_mem (key (by linarith) (field_apply_y a y)) (key (by positivity) (field_apply_u a u))

/-- **The core of the standard Weinstein handle** is the subspace `{y = 0, u = 0}`. -/
theorem mem_stableSubspace_weinsteinHandleField (ha : 0 < a) {v : WeinsteinHandleModel V U} :
    v ∈ (weinsteinHandleField V U a).stableSubspace ↔ v.fst.snd = 0 ∧ v.snd = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hy, hu⟩ ↦ ?_⟩
  · -- The `(y, u)` part of `v` is both stable and unstable.
    have h0 := Submodule.disjoint_def.1
      (isCompl_stableSubspace_unstableSubspace_weinsteinHandleField ha.ne'
        (by linarith)).disjoint _
      ((Submodule.add_mem_iff_right _ (x_mem_stableSubspace ha v.fst.fst)).1 (eq_add_add v ▸ h))
      (yu_mem_unstableSubspace (by linarith) v.fst.snd v.snd)
    exact ⟨by simpa using congr(($h0).fst.snd), by simpa using congr(($h0).snd)⟩
  · rw [show v = WithLp.toLp 2 (WithLp.toLp 2 (v.fst.fst, 0), 0) from
      ext_model (by simp) (by simpa) (by simpa)]
    exact x_mem_stableSubspace ha _

/-- **The cocore of the standard Weinstein handle** is the subspace `{x = 0}`. -/
theorem mem_unstableSubspace_weinsteinHandleField (ha : 0 ≤ a) {v : WeinsteinHandleModel V U} :
    v ∈ (weinsteinHandleField V U a).unstableSubspace ↔ v.fst.fst = 0 := by
  have hv := yu_mem_unstableSubspace (a := a) (by linarith) v.fst.snd v.snd
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · -- The `x` part of `v` is unstable, but its eigenvalue `-a` is not positive.
    by_contra hx
    have h0 : (WithLp.toLp 2 (WithLp.toLp 2 (v.fst.fst, 0), 0) : WeinsteinHandleModel V U) ≠ 0 :=
      fun h ↦ hx (by simpa using congr(($h).fst.fst))
    have := (ContinuousLinearMap.mem_unstableSubspace_iff_of_apply_eq_smul
      (field_apply_x a v.fst.fst) h0).1 ((Submodule.add_mem_iff_left _ hv).1 (eq_add_add v ▸ h))
    linarith
  · convert hv
    exact ext_model (by simpa) (by simp) (by simp)

/-- **The core of the standard Weinstein handle**, the stable set of the origin for the flow, is
`{y = 0, u = 0}`. -/
theorem tendsto_flowOf_weinsteinHandleField_atTop_iff (ha : 0 < a)
    {v : WeinsteinHandleModel V U} :
    Tendsto (fun t ↦ flowOf (I := 𝓘(ℝ, WeinsteinHandleModel V U))
      (fun w ↦ weinsteinHandleField V U a w) t v) atTop (𝓝 0) ↔ v.fst.snd = 0 ∧ v.snd = 0 := by
  simp only [ContinuousLinearMap.flowOf_apply, ← ContinuousLinearMap.mem_stableSubspace,
    mem_stableSubspace_weinsteinHandleField ha]

/-- **The cocore of the standard Weinstein handle**, the unstable set of the origin for the flow, is
`{x = 0}`. -/
theorem tendsto_flowOf_weinsteinHandleField_atBot_iff (ha : 0 ≤ a)
    {v : WeinsteinHandleModel V U} :
    Tendsto (fun t ↦ flowOf (I := 𝓘(ℝ, WeinsteinHandleModel V U))
      (fun w ↦ weinsteinHandleField V U a w) t v) atBot (𝓝 0) ↔ v.fst.fst = 0 := by
  simp only [ContinuousLinearMap.flowOf_apply, ← ContinuousLinearMap.mem_unstableSubspace,
    mem_unstableSubspace_weinsteinHandleField ha]

/-! ### Dimensions -/

/-- The core of the standard Weinstein handle has dimension `dim V`. -/
theorem finrank_stableSubspace_weinsteinHandleField (ha : 0 < a) :
    finrank ℝ (weinsteinHandleField V U a).stableSubspace = finrank ℝ V :=
  LinearEquiv.finrank_eq
    { toFun v := v.val.fst.fst
      map_add' _ _ := by simp
      map_smul' _ _ := by simp
      invFun x := ⟨_, x_mem_stableSubspace ha x⟩
      left_inv v := by
        obtain ⟨hy, hu⟩ := (mem_stableSubspace_weinsteinHandleField ha).1 v.property
        exact Subtype.ext (ext_model (by simp) (by simp [hy]) (by simp [hu]))
      right_inv _ := by simp }

variable (V U) in
/-- The model of the standard Weinstein handle has dimension `2 dim V + dim U`. -/
theorem finrank_weinsteinHandleModel :
    finrank ℝ (WeinsteinHandleModel V U) = 2 * finrank ℝ V + finrank ℝ U := by
  rw [(WithLp.linearEquiv 2 ℝ (WithLp 2 (V × V) × U)).finrank_eq, finrank_prod,
    (WithLp.linearEquiv 2 ℝ (V × V)).finrank_eq, finrank_prod, two_mul]

/-- The cocore of the standard Weinstein handle has dimension `dim V + dim U`. -/
theorem finrank_unstableSubspace_weinsteinHandleField (ha : 0 ≤ a) :
    finrank ℝ (weinsteinHandleField V U a).unstableSubspace = finrank ℝ V + finrank ℝ U := by
  rw [← finrank_prod]
  exact LinearEquiv.finrank_eq
    { toFun v := (v.val.fst.snd, v.val.snd)
      map_add' _ _ := by simp
      map_smul' _ _ := by simp
      invFun p := ⟨_, yu_mem_unstableSubspace (by linarith) p.1 p.2⟩
      left_inv v := Subtype.ext (ext_model
        (by simp [(mem_unstableSubspace_weinsteinHandleField ha).1 v.property]) (by simp) (by simp))
      right_inv _ := by simp }

/-! ### The symplectic form -/

/-- **The core of the standard Weinstein handle is isotropic.** -/
theorem isIsotropic_stableSubspace_weinsteinHandleField (τ : SymplecticForm U) (a : ℝ) :
    (stdSymplecticFormL2.prodL2 τ).IsIsotropic (weinsteinHandleField V U a).stableSubspace :=
  (isLinearLiouvilleField_weinsteinHandleField τ a).isIsotropic_stableSubspace

/-- **The cocore of the standard Weinstein handle is coisotropic.** -/
theorem isCoisotropic_unstableSubspace_weinsteinHandleField (τ : SymplecticForm U) (a : ℝ) :
    (stdSymplecticFormL2.prodL2 τ).IsCoisotropic (weinsteinHandleField V U a).unstableSubspace :=
  (isLinearLiouvilleField_weinsteinHandleField τ a).isCoisotropic_unstableSubspace

/-- **The core of the standard critical Weinstein handle is Lagrangian**: the case `U = 0`, of index
half the dimension. -/
theorem isLagrangian_stableSubspace_weinsteinHandleField [Subsingleton U] (τ : SymplecticForm U)
    (ha : 0 < a) :
    (stdSymplecticFormL2.prodL2 τ).IsLagrangian (weinsteinHandleField V U a).stableSubspace :=
  (isLinearLiouvilleField_weinsteinHandleField τ a).isLagrangian_stableSubspace <| by
    rw [finrank_stableSubspace_weinsteinHandleField ha, finrank_weinsteinHandleModel,
      finrank_zero_of_subsingleton (M := U), add_zero]

/-- **The cocore of the standard critical Weinstein handle is Lagrangian**: the case `U = 0`, of
index half the dimension. -/
theorem isLagrangian_unstableSubspace_weinsteinHandleField [Subsingleton U] (τ : SymplecticForm U)
    (ha : 0 ≤ a) :
    (stdSymplecticFormL2.prodL2 τ).IsLagrangian (weinsteinHandleField V U a).unstableSubspace :=
  (isLinearLiouvilleField_weinsteinHandleField τ a).isLagrangian_unstableSubspace <| by
    rw [finrank_unstableSubspace_weinsteinHandleField ha, finrank_weinsteinHandleModel,
      finrank_zero_of_subsingleton (M := U), add_zero, add_zero]

/-- **The standard Weinstein handle is a Weinstein handle** of index `dim V` at the origin, for the
flat metric. -/
theorem isWeinsteinHandleAt_weinsteinHandleField (τ : SymplecticForm U) (ha : 0 < a) :
    IsWeinsteinHandleAt (stdSymplecticFormL2.prodL2 τ).constSmooth
      ((stdSymplecticFormL2.prodL2 τ).linearPrimitive (weinsteinHandleField V U a))
      (fun v ↦ weinsteinHandleField V U a v) 0 (finrank ℝ V) :=
  finrank_stableSubspace_weinsteinHandleField (V := V) (U := U) ha ▸
    (isLinearLiouvilleField_weinsteinHandleField τ a).isWeinsteinHandleAt
      (hasLyapunovForm_weinsteinHandleField ha.ne' (by linarith))

end TauCeti
