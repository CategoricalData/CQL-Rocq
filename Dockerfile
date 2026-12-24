# Coq (Rocq) 9.3.1 with standard library 9.2.0, from the official image.
# Build:  docker build -t cql-coq-check .
# Run:    docker run --rm cql-coq-check
FROM rocq/rocq-prover:9.3.1
COPY --chown=rocq:rocq . /home/rocq/cql
WORKDIR /home/rocq/cql
ENV JOBS=8
CMD ["./check.sh"]
