package body Euclidean_Division
  with SPARK_Mode
is
   procedure Divide
     (A, B : in Natural;
      Q, R : out Natural)
   is
   begin
      Q := 0;
      R := A;

      while R >= B loop

         pragma Loop_Invariant
           (A = B * Q + R);

         pragma Loop_Variant (Decreases => R);

         R := R - B;
         Q := Q + 1;

      end loop;
   end Divide;
end Euclidean_Division;