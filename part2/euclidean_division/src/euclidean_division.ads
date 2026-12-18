package Euclidean_Division
  with SPARK_Mode
is
   procedure Divide
     (A, B : in Natural;
      Q, R : out Natural)
   with
     Pre  => B > 0,
     Post => A = B * Q + R
             and R < B;
end Euclidean_Division;